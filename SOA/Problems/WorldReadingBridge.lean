import SOA.Solomonoff.SymmetryOfInformation
import SOA.Solomonoff.Complexity

/-!
# Bridges that read the world, priced conditionally on it: Beauty and the Sailor's Child

`SOA.Problems.ContentTestMixture` prices bridges that test the *content* of a life, with a
price that does not depend on the world. Its audit (`lanes/p3.md`) found that the comparison of
Sleeping Beauty with the Sailor's Child made there came from leaving out the bridges that do
not look at content (address, subject census). This file is the re-model the audit asked for.

## The model

* A world is data: `WorldData α = List (ℕ × List α)`, the list of the persons who exist, each
  with a role tag (identity and structure) and a life (content).
* A bridge is a program that reads the whole world and outputs the position of the person whose
  stream is output: a program of a conditional prefix machine
  `W : CondPrefixMachine (WorldData α) ℕ`. Its price is its length, so the weight with which
  the person at position `i` of the world `z` is selected is `selWeight W z i = 2^{-K_W(i | z)}`,
  the conditional prefix complexity of the position given the world. Every computable way of
  choosing a person from the world is included, with price at most its own description length
  plus a constant (`CondPrefixMachine.Optimal.exists_K_selector_le`): the address bridge
  ("position `0`"), bridges that read role tags (the subject census), content tests, and maps
  between lives.
* `Scenario`: a finite probability space of lives; subject `A` (role `0`) with life `lifeA`,
  subject `B` (role `1`) with life `lifeB`, and tagged bystanders. On heads one subject exists
  (which one is decided by an independent fair variable), on tails both do. Sleeping Beauty is
  the case `lifeB = f ∘ lifeA` for a simple map `f`; the Sailor's Child is the case of unrelated
  lives. `cred W S h` is the credence in heads after the history `h`.

## Main results

* `Scenario.mass_bounds`: for an optimal `W` there is one
  constant `c` such that, for **every** scenario and every evidence `h` exclusive to `A`,
  `2^{-c} * (Q / 4) ≤ headsMass ≤ Q / 4` and `2^{-c} * (Q / 2) ≤ tailsMass ≤ Q / 2`, where `Q`
  is the probability that `A`'s life begins with `h`. Beauty and the Sailor's Child get the
  same interval; the lives do not enter.
* `exists_optimal_cred_eq_third`, `exists_optimal_cred_eq_half`: **subject `A`'s answer is a
  machine constant, the same for both problems.** There is an optimal `W` for which the
  credence in heads on evidence exclusive to `A` is `1/3` in every scenario, and another optimal
  `W` for which it is `1/2` in every scenario. The two machines price position `0`; they are
  not "the thirder rule" and "the halfer rule". On evidence exclusive to subject `B` the second
  machine gives `1/3` and the first gives at least `1/2` (`cred_B_halfMachine`,
  `le_cred_B_thirdMachine`).
* `CondPrefixMachine.Optimal.exists_K_worldHA_le_of_map`: Armstrong's §1.8 condition 4. If
  `lifeB = f (lifeA)` for a computable `f`, selecting `A` in the heads world costs at most a
  constant `c_f` more than in the tails world (insert the sibling `f (lifeA)` and run the
  tails program). `CondPrefixMachine.Optimal.exists_K_worldT_le`: the converse direction
  (delete the sibling) holds in every scenario. Neither theorem has content in this model:
  `CondPrefixMachine.Optimal.exists_K_zero_le` gives both conclusions for any two worlds
  whatever, with no `f`, because position `0` costs `O(1)` everywhere.
* `SiblingIncompressible`, `exists_scenario_siblingIncompressible`,
  `sailor_not_separated`: the Sailor's incompressibility hypothesis (the sibling's life has
  conditional complexity at least `n` given the world without the sibling) is satisfiable for
  every `n`, and scenarios satisfying it have the same credences `1/3` and `1/2` under the two
  machines above as every Beauty scenario. The hypothesis is not used in that proof (the two
  machine theorems hold for every scenario), and the same scenarios also satisfy
  `lifeB = f ∘ lifeA` for a computable (constant) `f`
  (`exists_scenario_siblingIncompressible_map`): "Beauty" and "Sailor" are not disjoint classes
  in the Lean; they differ only in the size of the constant `c_f`, which is not tracked.

## Fidelity

* *Source.* Armstrong, source/post.md §1.8: "There is a function `f` mapping `h_A` to `h_B`;
  this function is of low Kolmogorov complexity in the language `L`", and §1.9: Beauty with
  the room name before validation: "Halfer probabilities", Sailor's child: "Thirder
  probabilities".
* *Proved.* With bridges that read the world and are priced conditionally on it, condition 4
  yields a comparison of selection costs between the heads and the tails world
  (`exists_K_worldHA_le_of_map`), but the same comparison holds without it, with the constant
  of the address bridge (`exists_K_selector_le` with the selector `0`), because the role tags
  are part of the world. Hence no inequality between the credences of the two problems follows:
  each of the values `1/3` and `1/2` is attained for subject `A` in *all* scenarios by some
  optimal machine.
* *Refuted (in this model).* "Beauty is a halfer and the Sailor's Child a thirder, because the
  sibling's life is incompressible." `sailor_not_separated` gives, for every `n`, a scenario
  with `n`-incompressible sibling that has credence `1/2` under one optimal machine and `1/3`
  under another, exactly as Beauty has. No principled reason was found for pricing the subject
  census differently for the Sailor: it reads role tags only. (The last sentence is the lane's
  judgement, not a theorem.) What the refutation rests on is the encoding: `A` is at position
  `0` of every world in which `A` exists, so the selector "position `0`" finds `A` at cost
  `O(1)` without reading any life, and a difference of one bit, which is the whole difference
  between `1/3` and `1/2`, is below what optimality of `W` fixes.
* *Assumed.* Worlds list their persons with role tags, `A` first; evidence is exclusive to `A`
  (so `cred` is a credence after the label; nothing is proved about evidence the two subjects
  share).
  Weights are `2^{-K}` of the shortest program, not the sum over all programs. The semimeasure
  `P_L` sums over programs, so this is a real restriction: the two agree only up to a
  multiplicative constant (the conditional coding theorem, not formalised here), and the
  distinction between `1/3` and `1/2` is a factor of `2`. The *exact* values `1/3` and `1/2`
  for all scenarios are specific to shortest-program weights. For example a census with the
  programs "`0` ↦ `A`" and "`1` ↦ `B` if `B` exists, else `A`" gives `A` the weight `1/2` in
  both worlds under shortest programs (credence `1/3`), and `1` in the heads world against
  `1/2` in the tails world under sums (credence `1/2`). With sums the shortcut machines give
  values that depend on the world through the total weight of the remaining programs for
  position `0`; that they can be brought within any `ε` of `1/3` and of `1/2` uniformly in the
  scenario is expected and not formalised.
* *Excluded.* The dependence of the constant `c_f` on `K(f)` is not made explicit (`c_f` is
  shown to exist for each computable `f`). Worlds without role tags or positions (multisets of
  bare lives), where a bridge must find its person by content, are the model of
  `SOA.Problems.ContentTestMixture`; the audit's finding is that leaving out structure is what
  produced a difference there.
* *Negative test.* The two machine theorems are each other's negative test: no statement
  "`cred = 1/2` for Beauty for every optimal machine" or "`cred = 1/3` for the Sailor for every
  optimal machine" can hold. The hypothesis `Exclusive` is used: without it the heads world
  where only `B` exists also contributes (`Scenario.headsMass`). The machine theorems do not
  extend to subject `B` (`cred_B_halfMachine`, `le_cred_B_thirdMachine`). An optimal machine
  that gives both subjects `1/2`, or both `1/3`, is expected to exist (price positions `0` and
  `1` alike) and is not constructed.
* *Non-vacuity.* `exists_scenario_siblingIncompressible` constructs the scenarios; `Possible`
  holds for them. They have one outcome (`Ω = Unit`), so the lives are not random. No scenario
  with `lifeB = f ∘ lifeA` for a *simple* `f` is singled out, because simplicity of `f` is not
  expressed.

## References

* S. Armstrong, the post under study (source/post.md), §1.5–1.9.
-/

open scoped ENNReal
open Encodable Nat.Partrec InformationTheory

namespace SOA.Solomonoff

variable {γ γ' β : Type} [Primcodable γ] [Primcodable γ'] [Primcodable β]

/-! ### Partial conditionals and two machine constructions -/

/-- A conditional with two partial computable branches is partial computable. -/
theorem partrec_cond {α σ : Type} [Primcodable α] [Primcodable σ] {c : α → Bool}
    {f g : α →. σ} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec fun a => bif c a then f a else g a := by
  obtain ⟨cf, hcf⟩ := Partrec.exists_code_eval hf
  obtain ⟨cg, hcg⟩ := Partrec.exists_code_eval hg
  have hE : Partrec fun a : α => Code.eval (bif c a then cf else cg) (encode a) :=
    Code.eval_part.comp (Computable.cond hc (Computable.const cf) (Computable.const cg))
      Computable.encode
  have hD : Partrec fun a : α => (Code.eval (bif c a then cf else cg) (encode a)).bind
      fun n => ((decode n : Option σ) : Part σ) :=
    hE.bind (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  refine hD.of_eq fun a => ?_
  cases c a
  · simp [hcg, Part.bind_map]
  · simp [hcf, Part.bind_map]

namespace CondPrefixMachine

/-- The machine whose only program is the empty one, with output `b z`. -/
def ofSelector (b : γ → β) (hb : Computable b) : CondPrefixMachine γ β where
  run z q := bif decide (q = []) then Part.some (b z) else Part.none
  prefixFree z := by
    intro x hx y hy _
    have hnil : ∀ q : List Bool,
        (bif decide (q = []) then Part.some (b z) else (Part.none : Part β)).Dom → q = [] := by
      intro q hq
      by_contra hne
      simp [hne] at hq
    rw [hnil x hx, hnil y hy]
  comp := partrec_cond
    (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const []))
    (hb.comp Computable.fst).partrec Partrec.none

/-- **Every computable selector is cheap.** For an optimal conditional machine `W` and a
computable `b`, the conditional complexity of `b z` given `z` is bounded. -/
theorem Optimal.exists_K_selector_le {W : CondPrefixMachine γ β} (hW : W.Optimal) {b : γ → β}
    (hb : Computable b) : ∃ c : ℕ, ∀ z, W.K z (b z) ≤ c := by
  obtain ⟨c, hc⟩ := hW (ofSelector b hb)
  refine ⟨c, fun z => (hc z (b z)).trans ?_⟩
  have : (ofSelector b hb).K z (b z) ≤ ([] : List Bool).length :=
    K_le (W := ofSelector b hb) (by simp [ofSelector])
  simpa using add_le_add_left this (c : ℕ∞)

/-- **Complexity under a computable re-description of the condition.** -/
theorem Optimal.exists_K_le_comap {W : CondPrefixMachine γ β} (hW : W.Optimal)
    (W' : CondPrefixMachine γ' β) {g : γ → γ'} (hg : Computable g) :
    ∃ c : ℕ, ∀ z y, W.K z y ≤ W'.K (g z) y + c :=
  hW (W'.comap g hg)

/-- A lower bound for conditional complexity: every program for `y` is at least `n` long. -/
theorem le_K {W : CondPrefixMachine γ β} {z : γ} {y : β} {n : ℕ}
    (h : ∀ q, y ∈ W.run z q → n ≤ q.length) : (n : ℕ∞) ≤ W.K z y := by
  refine le_sInf ?_
  rintro _ ⟨q, hq, rfl⟩
  change (n : ℕ∞) ≤ (q.length : ℕ∞)
  exact_mod_cast h q hq

/-- The machine `W₀` with two shortcuts: the program `0` outputs `y₀` under the conditions
with `P z`, and `y₁` otherwise; the program `10` outputs `y₀`; the program `11q` runs `q` on
`W₀`. -/
def shortcut (W₀ : CondPrefixMachine γ β) (P : γ → Bool) (hP : Computable P) (y₀ y₁ : β) :
    CondPrefixMachine γ β where
  run z q := bif decide (q = [false]) then Part.some (bif P z then y₀ else y₁) else
    bif decide (q = [true, false]) then Part.some y₀ else
    bif decide (q.take 2 = [true, true]) then W₀.run z (q.drop 2) else Part.none
  prefixFree z := by
    have hdom : ∀ q : List Bool, (bif decide (q = [false]) then
        Part.some (bif P z then y₀ else y₁) else
        bif decide (q = [true, false]) then Part.some y₀ else
        bif decide (q.take 2 = [true, true]) then W₀.run z (q.drop 2) else Part.none).Dom →
        q = [false] ∨ q = [true, false] ∨
          ∃ q', q = true :: true :: q' ∧ (W₀.run z q').Dom := by
      intro q hq
      by_cases h1 : q = [false]
      · exact Or.inl h1
      by_cases h2 : q = [true, false]
      · exact Or.inr (Or.inl h2)
      by_cases h3 : q.take 2 = [true, true]
      · have hq' : q = true :: true :: q.drop 2 := by
          conv_lhs => rw [← List.take_append_drop 2 q, h3]
          rfl
        refine Or.inr (Or.inr ⟨q.drop 2, hq', ?_⟩)
        simpa [h1, h2, h3] using hq
      · simp [h1, h2, h3] at hq
    intro x hx y hy hxy
    rcases hdom x hx with rfl | rfl | ⟨x', rfl, hx'⟩ <;>
      rcases hdom y hy with rfl | rfl | ⟨y', rfl, hy'⟩ <;>
      simp only [List.cons_prefix_cons, List.prefix_nil, reduceCtorEq, false_and, and_false,
        true_and, List.nil_prefix, and_true, List.cons_ne_nil] at hxy <;> try rfl
    rw [W₀.prefixFree z x' hx' y' hy' hxy]
  comp := by
    have hsnd : Computable fun a : γ × List Bool => a.2 := Computable.snd
    refine partrec_cond (Primrec.eq.decide.to_comp.comp hsnd (Computable.const [false]))
      (Computable.cond (hP.comp Computable.fst) (Computable.const y₀)
        (Computable.const y₁)).partrec ?_
    refine partrec_cond (Primrec.eq.decide.to_comp.comp hsnd (Computable.const [true, false]))
      (Computable.const y₀).partrec ?_
    exact partrec_cond
      (Primrec.eq.decide.to_comp.comp
        (Primrec.list_take.to_comp.comp (Computable.const 2) hsnd)
        (Computable.const [true, true]))
      (W₀.comp.comp Computable.fst (Primrec.list_drop.to_comp.comp (Computable.const 2) hsnd))
      Partrec.none

section Shortcut

variable (W₀ : CondPrefixMachine γ β) (P : γ → Bool) (hP : Computable P) (y₀ y₁ : β)

theorem shortcut_run_false (z : γ) :
    (shortcut W₀ P hP y₀ y₁).run z [false] = Part.some (bif P z then y₀ else y₁) := by
  simp [shortcut]

theorem shortcut_run_true_false (z : γ) :
    (shortcut W₀ P hP y₀ y₁).run z [true, false] = Part.some y₀ := by
  simp [shortcut]

theorem shortcut_run_cons_cons (z : γ) (q : List Bool) :
    (shortcut W₀ P hP y₀ y₁).run z (true :: true :: q) = W₀.run z q := by
  simp [shortcut]

/-- Every program of the shortcut machine with output `y` is `0`, `10`, or `11q`. -/
theorem mem_shortcut_run {z : γ} {q : List Bool} {y : β}
    (h : y ∈ (shortcut W₀ P hP y₀ y₁).run z q) :
    (q = [false] ∧ y = bif P z then y₀ else y₁) ∨ (q = [true, false] ∧ y = y₀) ∨
      ∃ q', q = true :: true :: q' := by
  by_cases h1 : q = [false]
  · subst h1
    rw [shortcut_run_false] at h
    exact Or.inl ⟨rfl, Part.mem_some_iff.1 h⟩
  by_cases h2 : q = [true, false]
  · subst h2
    rw [shortcut_run_true_false] at h
    exact Or.inr (Or.inl ⟨rfl, Part.mem_some_iff.1 h⟩)
  by_cases h3 : q.take 2 = [true, true]
  · refine Or.inr (Or.inr ⟨q.drop 2, ?_⟩)
    conv_lhs => rw [← List.take_append_drop 2 q, h3]
    rfl
  · simp [shortcut, h1, h2, h3] at h

/-- The shortcut machine of an optimal machine is optimal. -/
theorem shortcut_optimal {W₀ : CondPrefixMachine γ β} (hW₀ : W₀.Optimal) :
    (shortcut W₀ P hP y₀ y₁).Optimal := by
  intro W'
  obtain ⟨c, hc⟩ := hW₀ W'
  refine ⟨c + 2, fun z y => ?_⟩
  have h2 : (shortcut W₀ P hP y₀ y₁).K z y ≤ W₀.K z y + 2 := by
    by_cases hK : W₀.K z y = ⊤
    · rw [hK, top_add]
      exact le_top
    obtain ⟨q, hq, hql⟩ := exists_eq_K hK
    rw [← hql]
    have := K_le (W := shortcut W₀ P hP y₀ y₁) (z := z) (q := true :: true :: q) (y := y)
      (by rwa [shortcut_run_cons_cons])
    refine this.trans (le_of_eq ?_)
    simp only [List.length_cons]
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  calc (shortcut W₀ P hP y₀ y₁).K z y ≤ W₀.K z y + 2 := h2
    _ ≤ W'.K z y + c + 2 := add_le_add_left (hc z y) 2
    _ = W'.K z y + (c + 2 : ℕ) := by push_cast; rw [add_assoc]

/-- Under a condition with `P z`, the output `y₀` has complexity exactly `1`. -/
theorem K_shortcut_of_pos {z : γ} (hz : P z = true) :
    (shortcut W₀ P hP y₀ y₁).K z y₀ = (1 : ℕ) := by
  refine le_antisymm ?_ (le_K fun q hq => ?_)
  · have := K_le (W := shortcut W₀ P hP y₀ y₁) (z := z) (q := [false]) (y := y₀)
      (by rw [shortcut_run_false, hz]; exact Part.mem_some _)
    simpa using this
  · rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩ <;> simp

/-- Under a condition without `P z`, the output `y₀ ≠ y₁` has complexity exactly `2`. -/
theorem K_shortcut_of_neg {z : γ} (hz : P z = false) (hy : y₀ ≠ y₁) :
    (shortcut W₀ P hP y₀ y₁).K z y₀ = (2 : ℕ) := by
  refine le_antisymm ?_ (le_K fun q hq => ?_)
  · have := K_le (W := shortcut W₀ P hP y₀ y₁) (z := z) (q := [true, false]) (y := y₀)
      (by rw [shortcut_run_true_false]; exact Part.mem_some _)
    simpa using this
  · rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩
    · rw [hz] at h
      exact absurd h hy
    · simp
    · simp

/-- Under a condition without `P z`, the output `y₁` has complexity exactly `1` (audit
check). -/
theorem K_shortcut_snd_of_neg {z : γ} (hz : P z = false) :
    (shortcut W₀ P hP y₀ y₁).K z y₁ = (1 : ℕ) := by
  refine le_antisymm ?_ (le_K fun q hq => ?_)
  · have := K_le (W := shortcut W₀ P hP y₀ y₁) (z := z) (q := [false]) (y := y₁)
      (by rw [shortcut_run_false, hz]; exact Part.mem_some _)
    simpa using this
  · rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩ <;> simp

/-- Under a condition with `P z`, the output `y₁ ≠ y₀` has complexity at least `2` (audit
check). -/
theorem two_le_K_shortcut_snd_of_pos {z : γ} (hz : P z = true) (hy : y₀ ≠ y₁) :
    ((2 : ℕ) : ℕ∞) ≤ (shortcut W₀ P hP y₀ y₁).K z y₁ := by
  refine le_K fun q hq => ?_
  rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩
  · rw [hz] at h
    exact absurd h.symm hy
  · simp
  · simp

end Shortcut

end CondPrefixMachine

end SOA.Solomonoff

namespace SOA.Problems.WorldReading

open SOA.Solomonoff
open Classical

variable {α : Type} [Primcodable α]

/-! ### Worlds as data, and the selection weight of a person -/

/-- **A world as data**: the list of the persons who exist, each with a role tag (identity and
structure) and a life (content). -/
abbrev WorldData (α : Type) := List (ℕ × List α)

/-- The weight with which the bridges of `W` select the person at position `i` of the world
`z`: `2^{-K_W(i | z)}`. -/
noncomputable def selWeight (W : CondPrefixMachine (WorldData α) ℕ) (z : WorldData α) (i : ℕ) :
    ℝ≥0∞ :=
  twoPowNeg (W.K z i)

theorem selWeight_le_one (W : CondPrefixMachine (WorldData α) ℕ) (z : WorldData α) (i : ℕ) :
    selWeight W z i ≤ 1 :=
  twoPowNeg_le_one _

/-- The weight of the history `h` in the world `z`: the total selection weight of the persons
whose life begins with `h`. -/
noncomputable def streamWeight (W : CondPrefixMachine (WorldData α) ℕ) (z : WorldData α)
    (h : List α) : ℝ≥0∞ :=
  ∑ i : Fin z.length, if h <+: (z.get i).2 then selWeight W z i else 0

theorem streamWeight_cons (W : CondPrefixMachine (WorldData α) ℕ) (p : ℕ × List α)
    (rest : WorldData α) (h : List α) (hrest : ∀ r ∈ rest, ¬h <+: r.2) :
    streamWeight W (p :: rest) h = if h <+: p.2 then selWeight W (p :: rest) 0 else 0 := by
  have hsucc : ∀ i : Fin rest.length,
      (if h <+: ((p :: rest).get i.succ).2 then selWeight W (p :: rest) (i.succ : Fin _) else 0)
        = 0 := fun i => ite_eq_right (hrest _ (List.get_mem rest i))
  change (∑ i : Fin (rest.length + 1),
    if h <+: ((p :: rest).get i).2 then selWeight W (p :: rest) i else 0) = _
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => hsucc i, add_zero]
  rfl

/-! ### Incubator-type scenarios -/

/-- An incubator-type scenario. `Ω` is the randomness of the lives, with law `μ`. Subject `A`
(role tag `0`) lives `lifeA ω`, subject `B` (role tag `1`) lives `lifeB ω`, and the bystanders
`crowd ω` carry other role tags. A fair coin and an independent fair variable decide who
exists: on heads one of the subjects, on tails both; bystanders always. -/
structure Scenario (α : Type) where
  /-- The randomness of the lives. -/
  Ω : Type
  /-- There are finitely many outcomes. -/
  [fintypeΩ : Fintype Ω]
  /-- The law of the lives. -/
  μ : Ω → ℝ≥0∞
  /-- The law is a probability distribution. -/
  sum_μ : ∑ ω, μ ω = 1
  /-- The life of subject `A`. -/
  lifeA : Ω → List α
  /-- The life of subject `B`. -/
  lifeB : Ω → List α
  /-- The bystanders, with their role tags. -/
  crowd : Ω → WorldData α
  /-- No bystander carries the role tag of subject `B`. -/
  crowd_role : ∀ ω, ∀ p ∈ crowd ω, p.1 ≠ 1

attribute [instance] Scenario.fintypeΩ

namespace Scenario

variable (S : Scenario α)

/-- The heads world in which subject `A` exists. -/
def worldHA (ω : S.Ω) : WorldData α := (0, S.lifeA ω) :: S.crowd ω

/-- The heads world in which subject `B` exists. -/
def worldHB (ω : S.Ω) : WorldData α := (1, S.lifeB ω) :: S.crowd ω

/-- The tails world: both subjects exist. -/
def worldT (ω : S.Ω) : WorldData α := (0, S.lifeA ω) :: (1, S.lifeB ω) :: S.crowd ω

/-- The evidence `h` is exclusive to subject `A`: no life of subject `B` or of a bystander
begins with it. -/
def Exclusive (h : List α) : Prop := ∀ ω, ¬h <+: S.lifeB ω ∧ ∀ p ∈ S.crowd ω, ¬h <+: p.2

/-- The evidence `h` has positive probability for subject `A`. -/
def Possible (h : List α) : Prop := ∃ ω, S.μ ω ≠ 0 ∧ h <+: S.lifeA ω

/-- The probability that the life of subject `A` begins with `h`. -/
noncomputable def evidenceProb (h : List α) : ℝ≥0∞ :=
  ∑ ω, S.μ ω * if h <+: S.lifeA ω then 1 else 0

/-- The weight of `h` on heads (each of the two heads worlds has prior `1/4`). -/
noncomputable def headsMass (W : CondPrefixMachine (WorldData α) ℕ) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * streamWeight W (S.worldHA ω) h +
    4⁻¹ * ∑ ω, S.μ ω * streamWeight W (S.worldHB ω) h

/-- The weight of `h` on tails (prior `1/2`). -/
noncomputable def tailsMass (W : CondPrefixMachine (WorldData α) ℕ) (h : List α) : ℝ≥0∞ :=
  2⁻¹ * ∑ ω, S.μ ω * streamWeight W (S.worldT ω) h

/-- The credence in heads after the history `h`. -/
noncomputable def cred (W : CondPrefixMachine (WorldData α) ℕ) (h : List α) : ℝ≥0∞ :=
  S.headsMass W h / (S.headsMass W h + S.tailsMass W h)

variable {S} {W : CondPrefixMachine (WorldData α) ℕ} {h : List α}

theorem streamWeight_worldHA (hex : S.Exclusive h) (ω : S.Ω) :
    streamWeight W (S.worldHA ω) h =
      if h <+: S.lifeA ω then selWeight W (S.worldHA ω) 0 else 0 := by
  rw [worldHA, streamWeight_cons W _ _ h (hex ω).2]

theorem streamWeight_worldHB (hex : S.Exclusive h) (ω : S.Ω) :
    streamWeight W (S.worldHB ω) h = 0 := by
  rw [worldHB, streamWeight_cons W _ _ h (hex ω).2]
  exact ite_eq_right (hex ω).1

theorem streamWeight_worldT (hex : S.Exclusive h) (ω : S.Ω) :
    streamWeight W (S.worldT ω) h =
      if h <+: S.lifeA ω then selWeight W (S.worldT ω) 0 else 0 := by
  rw [worldT, streamWeight_cons W _ _ h fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    exacts [(hex ω).1, (hex ω).2 r hr]]

omit [Primcodable α] in
theorem evidenceProb_le_one (h : List α) : S.evidenceProb h ≤ 1 := by
  rw [← S.sum_μ]
  exact Finset.sum_le_sum fun ω _ => by split_ifs <;> simp

omit [Primcodable α] in
theorem evidenceProb_ne_zero (hpos : S.Possible h) : S.evidenceProb h ≠ 0 := by
  obtain ⟨ω, hμ, hω⟩ := hpos
  intro h0
  have := Finset.single_le_sum (f := fun ω => S.μ ω * if h <+: S.lifeA ω then 1 else 0)
    (fun _ _ => zero_le) (Finset.mem_univ ω)
  rw [show (∑ ω, S.μ ω * if h <+: S.lifeA ω then 1 else 0) = 0 from h0] at this
  simp only [hω, ite_true, mul_one, nonpos_iff_eq_zero] at this
  exact hμ this

omit [Primcodable α] in
private theorem sum_mul_ite_le {a : ℝ≥0∞} {g : S.Ω → ℝ≥0∞} (hg : ∀ ω, g ω ≤ a) :
    (∑ ω, S.μ ω * if h <+: S.lifeA ω then g ω else 0) ≤ a * S.evidenceProb h := by
  rw [evidenceProb, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs
  · calc S.μ ω * g ω ≤ S.μ ω * a := mul_le_mul_right (hg ω) _
      _ = a * (S.μ ω * 1) := by ring
  · simp

omit [Primcodable α] in
private theorem le_sum_mul_ite {a : ℝ≥0∞} {g : S.Ω → ℝ≥0∞} (hg : ∀ ω, a ≤ g ω) :
    a * S.evidenceProb h ≤ ∑ ω, S.μ ω * if h <+: S.lifeA ω then g ω else 0 := by
  rw [evidenceProb, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs
  · calc a * (S.μ ω * 1) = S.μ ω * a := by ring
      _ ≤ S.μ ω * g ω := mul_le_mul_right (hg ω) _
  · simp

theorem headsMass_eq (hex : S.Exclusive h) :
    S.headsMass W h =
      4⁻¹ * ∑ ω, S.μ ω * if h <+: S.lifeA ω then selWeight W (S.worldHA ω) 0 else 0 := by
  simp only [headsMass, streamWeight_worldHA hex, streamWeight_worldHB hex, mul_zero,
    Finset.sum_const_zero, add_zero]

theorem tailsMass_eq (hex : S.Exclusive h) :
    S.tailsMass W h =
      2⁻¹ * ∑ ω, S.μ ω * if h <+: S.lifeA ω then selWeight W (S.worldT ω) 0 else 0 := by
  simp only [tailsMass, streamWeight_worldT hex]

/-- If `A` is selected with the same weight `a` in every heads world, the heads mass is
`a * Q / 4`. -/
theorem headsMass_eq_of_forall (hex : S.Exclusive h) {a : ℝ≥0∞}
    (ha : ∀ ω, selWeight W (S.worldHA ω) 0 = a) :
    S.headsMass W h = 4⁻¹ * (a * S.evidenceProb h) := by
  rw [headsMass_eq hex]
  exact congrArg _ (le_antisymm (sum_mul_ite_le fun ω => (ha ω).le)
    (le_sum_mul_ite fun ω => (ha ω).ge))

/-- If `A` is selected with the same weight `a` in every tails world, the tails mass is
`a * Q / 2`. -/
theorem tailsMass_eq_of_forall (hex : S.Exclusive h) {a : ℝ≥0∞}
    (ha : ∀ ω, selWeight W (S.worldT ω) 0 = a) :
    S.tailsMass W h = 2⁻¹ * (a * S.evidenceProb h) := by
  rw [tailsMass_eq hex]
  exact congrArg _ (le_antisymm (sum_mul_ite_le fun ω => (ha ω).le)
    (le_sum_mul_ite fun ω => (ha ω).ge))

end Scenario

/-! ### The same interval for every scenario -/

/-- **The lives do not enter.** For an optimal `W` there is a constant `c` such that in every
scenario, for every evidence `h` exclusive to `A`, with `Q` the probability that `A`'s life
begins with `h`:

  `2^{-c} * (Q / 4) ≤ headsMass ≤ Q / 4`  and  `2^{-c} * (Q / 2) ≤ tailsMass ≤ Q / 2`.

The constant is the price of the address bridge "position `0`". Sleeping Beauty and the
Sailor's Child are scenarios; they get the same bounds. -/
theorem Scenario.mass_bounds {W : CondPrefixMachine (WorldData α) ℕ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (2⁻¹ ^ c * (4⁻¹ * S.evidenceProb h) ≤ S.headsMass W h ∧
        S.headsMass W h ≤ 4⁻¹ * S.evidenceProb h) ∧
      (2⁻¹ ^ c * (2⁻¹ * S.evidenceProb h) ≤ S.tailsMass W h ∧
        S.tailsMass W h ≤ 2⁻¹ * S.evidenceProb h) := by
  obtain ⟨c, hc⟩ := hW.exists_K_selector_le (b := fun _ : WorldData α => (0 : ℕ))
    (Computable.const 0)
  have hsel : ∀ z : WorldData α, (2⁻¹ : ℝ≥0∞) ^ c ≤ selWeight W z 0 := fun z => by
    rw [← twoPowNeg_coe]
    exact twoPowNeg_antitone (hc z)
  refine ⟨c, fun S h hex => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [Scenario.headsMass_eq hex, mul_left_comm]
    exact mul_le_mul_right (Scenario.le_sum_mul_ite (S := S) (h := h)
      (g := fun ω => selWeight W (S.worldHA ω) 0) fun ω => hsel _) _
  · rw [Scenario.headsMass_eq hex]
    refine mul_le_mul_right ?_ _
    simpa using Scenario.sum_mul_ite_le (S := S) (h := h) (a := 1)
      (g := fun ω => selWeight W (S.worldHA ω) 0) fun ω => selWeight_le_one W _ 0
  · rw [Scenario.tailsMass_eq hex, mul_left_comm]
    exact mul_le_mul_right (Scenario.le_sum_mul_ite (S := S) (h := h)
      (g := fun ω => selWeight W (S.worldT ω) 0) fun ω => hsel _) _
  · rw [Scenario.tailsMass_eq hex]
    refine mul_le_mul_right ?_ _
    simpa using Scenario.sum_mul_ite_le (S := S) (h := h) (a := 1)
      (g := fun ω => selWeight W (S.worldT ω) 0) fun ω => selWeight_le_one W _ 0

/-! ### The answer is a machine constant, the same for both problems -/

private theorem two_mul_four_inv : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private theorem div_add_mul_self {x : ℝ≥0∞} (k : ℝ≥0∞) (hx0 : x ≠ 0) (hxtop : x ≠ ⊤) :
    x / (x + k * x) = (1 + k)⁻¹ := by
  rw [show x + k * x = (1 + k) * x by ring, show x / ((1 + k) * x) = 1 * x / ((1 + k) * x) by
    rw [one_mul], ENNReal.mul_div_mul_right _ _ hx0 hxtop, one_div]

/-- **An optimal machine for which subject `A` is a thirder in every scenario.** There is an
optimal conditional machine `W` such that in every scenario, for every evidence that is
exclusive to `A` and possible, the credence in heads is `1/3`. The machine gives position `0`
a one-bit program in every world. Subject `B` is not a thirder under it
(`le_cred_B_thirdMachine`). The exact value uses shortest-program weights (module doc,
*Assumed*). -/
theorem exists_optimal_cred_eq_third (α : Type) [Primcodable α] :
    ∃ W : CondPrefixMachine (WorldData α) ℕ, W.Optimal ∧
      ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h → S.cred W h = 3⁻¹ := by
  obtain ⟨W₀, hW₀⟩ := CondPrefixMachine.exists_optimal (WorldData α) ℕ
  have hP : Computable fun _ : WorldData α => true := Computable.const true
  refine ⟨CondPrefixMachine.shortcut W₀ _ hP 0 1,
    CondPrefixMachine.shortcut_optimal _ hP 0 1 hW₀, fun S h hex hpos => ?_⟩
  have hsel : ∀ z : WorldData α,
      selWeight (CondPrefixMachine.shortcut W₀ _ hP 0 1) z 0 = 2⁻¹ ^ 1 := fun z => by
    rw [selWeight, CondPrefixMachine.K_shortcut_of_pos W₀ _ hP 0 1 (z := z) rfl, twoPowNeg_coe]
  set x := 4⁻¹ * (2⁻¹ ^ 1 * S.evidenceProb h) with hx
  have hQtop : S.evidenceProb h ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (S.evidenceProb_le_one h)
  have hx0 : x ≠ 0 :=
    mul_ne_zero (by simp) (mul_ne_zero (by simp) (Scenario.evidenceProb_ne_zero hpos))
  have hxtop : x ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hQtop)
  have hT : (2⁻¹ : ℝ≥0∞) * (2⁻¹ ^ 1 * S.evidenceProb h) = 2 * x := by
    rw [hx, ← two_mul_four_inv]
    ring
  rw [Scenario.cred, Scenario.headsMass_eq_of_forall hex fun ω => hsel _,
    Scenario.tailsMass_eq_of_forall hex fun ω => hsel _, ← hx, hT,
    div_add_mul_self 2 hx0 hxtop]
  norm_num

/-- The predicate "the second person of the world is not subject `B`": true in the heads
worlds, false in the tails worlds. -/
def notPair (z : WorldData α) : Bool := !decide ((z.getD 1 (0, [])).1 = 1)

theorem computable_notPair : Computable (notPair (α := α)) :=
  (Primrec.not.comp (Primrec.eq.decide.comp
    (Primrec.fst.comp ((Primrec.list_getD (0, [])).comp Primrec.id (Primrec.const 1)))
    (Primrec.const 1))).to_comp

omit [Primcodable α] in
theorem notPair_worldHA (S : Scenario α) (ω : S.Ω) : notPair (S.worldHA ω) = true := by
  have hrole := S.crowd_role ω
  unfold notPair Scenario.worldHA
  generalize S.crowd ω = cr at hrole ⊢
  rcases cr with _ | ⟨p, rest⟩
  · simp
  · have := hrole p List.mem_cons_self
    simp [this]

omit [Primcodable α] in
theorem notPair_worldT (S : Scenario α) (ω : S.Ω) : notPair (S.worldT ω) = false := by
  simp [notPair, Scenario.worldT]

/-- **An optimal machine for which subject `A` is a halfer in every scenario.** There is an
optimal conditional machine `W` such that in every scenario, for every evidence that is
exclusive to `A` and possible, the credence in heads is `1/2`. The machine gives position `0`
a one-bit program in the heads worlds and a two-bit program in the tails worlds, where the
one-bit program names position `1` instead. It is not a census: under it subject `B` is a
thirder (`cred_B_halfMachine`). The exact value uses shortest-program weights (module doc,
*Assumed*). -/
theorem exists_optimal_cred_eq_half (α : Type) [Primcodable α] :
    ∃ W : CondPrefixMachine (WorldData α) ℕ, W.Optimal ∧
      ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h → S.cred W h = 2⁻¹ := by
  obtain ⟨W₀, hW₀⟩ := CondPrefixMachine.exists_optimal (WorldData α) ℕ
  refine ⟨CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1,
    CondPrefixMachine.shortcut_optimal _ computable_notPair 0 1 hW₀, fun S h hex hpos => ?_⟩
  have hselH : ∀ ω, selWeight (CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1)
      (S.worldHA ω) 0 = 2⁻¹ ^ 1 := fun ω => by
    rw [selWeight, CondPrefixMachine.K_shortcut_of_pos W₀ _ computable_notPair 0 1
      (notPair_worldHA S ω), twoPowNeg_coe]
  have hselT : ∀ ω, selWeight (CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1)
      (S.worldT ω) 0 = 2⁻¹ ^ 2 := fun ω => by
    rw [selWeight, CondPrefixMachine.K_shortcut_of_neg W₀ _ computable_notPair 0 1
      (notPair_worldT S ω) (by decide), twoPowNeg_coe]
  set x := 4⁻¹ * (2⁻¹ ^ 1 * S.evidenceProb h) with hx
  have hQtop : S.evidenceProb h ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (S.evidenceProb_le_one h)
  have hx0 : x ≠ 0 :=
    mul_ne_zero (by simp) (mul_ne_zero (by simp) (Scenario.evidenceProb_ne_zero hpos))
  have hxtop : x ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hQtop)
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  have hT : (2⁻¹ : ℝ≥0∞) * (2⁻¹ ^ 2 * S.evidenceProb h) = 1 * x := by
    rw [hx, h4]
    ring
  rw [Scenario.cred, Scenario.headsMass_eq_of_forall hex hselH,
    Scenario.tailsMass_eq_of_forall hex hselT, ← hx, hT, div_add_mul_self 1 hx0 hxtop]
  norm_num

/-! ### The two machines are about position `0`, not about thirders and halfers

Audit checks. In the scenario with one outcome and no bystanders, where `A` lives `[a]` and `B`
lives `[b]`, the evidence `[b]` is exclusive to subject `B`. The machine of
`exists_optimal_cred_eq_half` gives it the credence `1/3`, and the machine of
`exists_optimal_cred_eq_third` a credence of at least `1/2`. -/

/-- One outcome, no bystanders: `A` lives `[a]` and `B` lives `[b]`. -/
def pairScenario (a b : α) : Scenario α where
  Ω := Unit
  μ := fun _ => 1
  sum_μ := by simp
  lifeA := fun _ => [a]
  lifeB := fun _ => [b]
  crowd := fun _ => []
  crowd_role := by simp

/-- The credence of subject `B` in `pairScenario`, in terms of two selection weights. -/
theorem cred_pairScenario_B (W : CondPrefixMachine (WorldData α) ℕ) {a b : α} (hab : a ≠ b) :
    (pairScenario a b).cred W [b] =
      4⁻¹ * selWeight W [(1, [b])] 0 /
        (4⁻¹ * selWeight W [(1, [b])] 0 + 2⁻¹ * selWeight W [(0, [a]), (1, [b])] 1) := by
  have hba : ¬[b] <+: [a] := by simp [hab.symm]
  have h1 : streamWeight W [(0, [a])] [b] = 0 := by
    rw [streamWeight_cons W _ _ _ (by simp)]
    exact ite_eq_right hba
  have h2 : streamWeight W [(1, [b])] [b] = selWeight W [(1, [b])] 0 := by
    rw [streamWeight_cons W _ _ _ (by simp)]
    exact ite_eq_left (List.prefix_refl _)
  have h3 : streamWeight W [(0, [a]), (1, [b])] [b] = selWeight W [(0, [a]), (1, [b])] 1 := by
    change (∑ i : Fin 2, if [b] <+: ([(0, [a]), (1, [b])].get i).2 then
      selWeight W [(0, [a]), (1, [b])] i else 0) = _
    rw [Fin.sum_univ_two]
    simp [hab.symm]
  have hH : (pairScenario a b).headsMass W [b] = 4⁻¹ * selWeight W [(1, [b])] 0 := by
    change 4⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(0, [a])] [b] +
      4⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(1, [b])] [b] = _
    simp [h1, h2]
  have hT : (pairScenario a b).tailsMass W [b] = 2⁻¹ * selWeight W [(0, [a]), (1, [b])] 1 := by
    change 2⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(0, [a]), (1, [b])] [b] = _
    simp [h3]
  rw [Scenario.cred, hH, hT]

/-- **Under the machine of `exists_optimal_cred_eq_half`, subject `B` is a thirder.** `W₀` is
arbitrary; with an optimal `W₀` this is the machine of that theorem. -/
theorem cred_B_halfMachine (W₀ : CondPrefixMachine (WorldData α) ℕ) {a b : α} (hab : a ≠ b) :
    (pairScenario a b).cred
      (CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1) [b] = 3⁻¹ := by
  have hH : selWeight (CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1)
      [(1, [b])] 0 = 2⁻¹ ^ 1 := by
    rw [selWeight, CondPrefixMachine.K_shortcut_of_pos W₀ _ computable_notPair 0 1
      (z := [(1, [b])]) (by simp [notPair]), twoPowNeg_coe]
  have hT : selWeight (CondPrefixMachine.shortcut W₀ notPair computable_notPair 0 1)
      [(0, [a]), (1, [b])] 1 = 2⁻¹ ^ 1 := by
    rw [selWeight, CondPrefixMachine.K_shortcut_snd_of_neg W₀ _ computable_notPair 0 1
      (z := [(0, [a]), (1, [b])]) (by simp [notPair]), twoPowNeg_coe]
  rw [cred_pairScenario_B _ hab, hH, hT]
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 = 2 * (4⁻¹ * 2⁻¹ ^ 1) := by
    rw [← two_mul_four_inv]
    ring
  rw [h4, div_add_mul_self 2 (by simp) (ENNReal.mul_ne_top (by simp) (by simp))]
  norm_num

/-- **Under the machine of `exists_optimal_cred_eq_third`, subject `B` has credence at least
`1/2`.** `W₀` is arbitrary; with an optimal `W₀` this is the machine of that theorem. -/
theorem le_cred_B_thirdMachine (W₀ : CondPrefixMachine (WorldData α) ℕ) {a b : α}
    (hab : a ≠ b) :
    2⁻¹ ≤ (pairScenario a b).cred
      (CondPrefixMachine.shortcut W₀ (fun _ => true) (Computable.const true) 0 1) [b] := by
  set W := CondPrefixMachine.shortcut W₀ (fun _ : WorldData α => true)
    (Computable.const true) 0 1
  have hH : selWeight W [(1, [b])] 0 = 2⁻¹ ^ 1 := by
    rw [selWeight, CondPrefixMachine.K_shortcut_of_pos W₀ _ (Computable.const true) 0 1
      (z := [(1, [b])]) rfl, twoPowNeg_coe]
  have hT : selWeight W [(0, [a]), (1, [b])] 1 ≤ 2⁻¹ ^ 2 := by
    rw [selWeight, ← twoPowNeg_coe]
    exact twoPowNeg_antitone (CondPrefixMachine.two_le_K_shortcut_snd_of_pos W₀ _
      (Computable.const true) 0 1 rfl (by decide))
  rw [cred_pairScenario_B _ hab, hH]
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 2 = 4⁻¹ * 2⁻¹ ^ 1 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    ring
  have hx0 : (4 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 ≠ 0 := by simp
  have hxtop : (4 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  calc (2 : ℝ≥0∞)⁻¹ = 4⁻¹ * 2⁻¹ ^ 1 / (4⁻¹ * 2⁻¹ ^ 1 + 1 * (4⁻¹ * 2⁻¹ ^ 1)) := by
        rw [div_add_mul_self 1 hx0 hxtop]; norm_num
    _ ≤ _ := by
        refine ENNReal.div_le_div_left ?_ _
        rw [one_mul, ← h4]
        gcongr

/-! ### Condition 4: a map between the lives -/

/-- **Position `0` costs `O(1)` in every world** (audit check). For an optimal `W` there is a
constant `c` with `W.K z 0 ≤ W.K z' 0 + c` for any two worlds. The two theorems below are
instances of this; their hypotheses on the scenario and on `f` are not needed for their
conclusions. -/
theorem _root_.SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_zero_le
    {W : CondPrefixMachine (WorldData α) ℕ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z z' : WorldData α, W.K z 0 ≤ W.K z' 0 + c := by
  obtain ⟨c, hc⟩ := hW.exists_K_selector_le (b := fun _ : WorldData α => (0 : ℕ))
    (Computable.const 0)
  exact ⟨c, fun z z' => (hc z).trans le_add_self⟩

/-- **Deleting the sibling.** For an optimal `W` there is a constant `c` such that in every
scenario selecting `A` in the tails world costs at most `c` more than in the heads world. -/
theorem _root_.SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_worldT_le
    {W : CondPrefixMachine (WorldData α) ℕ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (S : Scenario α) (ω : S.Ω),
      W.K (S.worldT ω) 0 ≤ W.K (S.worldHA ω) 0 + c := by
  have hg : Computable fun z : WorldData α => z.take 1 ++ z.drop 2 :=
    (Primrec.list_append.comp (Primrec.list_take.comp (Primrec.const 1) Primrec.id)
      (Primrec.list_drop.comp (Primrec.const 2) Primrec.id)).to_comp
  obtain ⟨c, hc⟩ := hW.exists_K_le_comap W hg
  exact ⟨c, fun S ω => hc (S.worldT ω) 0⟩

/-- **Armstrong's condition 4, as a comparison of selection costs.** Let `f` be a computable
map between lives. For an optimal `W` there is a constant `c` (depending on `f`) such that in
every scenario with `lifeB = f ∘ lifeA`, selecting `A` in the heads world costs at most `c`
more than in the tails world: insert the sibling with life `f (lifeA)` and run the tails
program. In this model the conclusion holds with a constant that does not depend on `f`, and
without the hypothesis on the scenario (`Optimal.exists_K_zero_le`); the proof by inserting the
sibling is the one that would matter in a model where `A` has no fixed position. The
hypothesis asks only that `f` be computable, which every one-outcome scenario satisfies
(`exists_scenario_siblingIncompressible_map`). -/
theorem _root_.SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_worldHA_le_of_map
    {W : CondPrefixMachine (WorldData α) ℕ} (hW : W.Optimal) {f : List α → List α}
    (hf : Computable f) :
    ∃ c : ℕ, ∀ S : Scenario α, (∀ ω, S.lifeB ω = f (S.lifeA ω)) → ∀ ω : S.Ω,
      W.K (S.worldHA ω) 0 ≤ W.K (S.worldT ω) 0 + c := by
  have hg : Computable fun z : WorldData α => z.take 1 ++ (1, f z.headI.2) :: z.drop 1 :=
    Primrec.list_append.to_comp.comp
      (Primrec.list_take.to_comp.comp (Computable.const 1) Computable.id)
      (Computable.list_cons.comp
        (Computable.pair (Computable.const 1)
          (hf.comp (Computable.snd.comp Primrec.list_headI.to_comp)))
        (Primrec.list_drop.to_comp.comp (Computable.const 1) Computable.id))
  obtain ⟨c, hc⟩ := hW.exists_K_le_comap W hg
  refine ⟨c, fun S hS ω => ?_⟩
  have := hc (S.worldHA ω) 0
  simpa [Scenario.worldHA, Scenario.worldT, hS ω] using this

/-! ### The Sailor's incompressibility hypothesis -/

/-- **The sibling is `n`-incompressible**: in every outcome, the life of subject `B` has
conditional prefix complexity above `n` given the heads world of subject `A` (the world
without the sibling), for the conditional machine `W'` on lives. `W'` is arbitrary; the
definition means incompressibility only when `W'` is optimal (for a machine with no programs it
holds for every `n`). -/
def SiblingIncompressible (W' : CondPrefixMachine (WorldData α) (List α)) (S : Scenario α)
    (n : ℕ) : Prop :=
  ∀ ω, (n : ℕ∞) < W'.K (S.worldHA ω) (S.lifeB ω)

/-- **Incompressible siblings exist.** For every `n` and two different symbols `a`, `b` there
is a scenario without bystanders in which `A` lives `[a]`, the sibling's life begins with `b`
and is `n`-incompressible, and the evidence `[a]` is exclusive to `A` and possible. -/
theorem exists_scenario_siblingIncompressible (W' : CondPrefixMachine (WorldData α) (List α))
    (n : ℕ) {a b : α} (hab : a ≠ b) :
    ∃ S : Scenario α, SiblingIncompressible W' S n ∧ S.Exclusive [a] ∧ S.Possible [a] := by
  have hfin : {y : List α | (2⁻¹ : ℝ≥0∞) ^ n ≤
      twoPowNeg ((W'.fix [(0, [a])]).KP y)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (W'.fix _).tsum_twoPowNeg_KP_le_one) (by simp)
  have : Nonempty α := ⟨a⟩
  obtain ⟨y, ⟨l, rfl⟩, hy⟩ :=
    (Set.infinite_range_of_injective (List.cons_injective (a := b))).exists_notMem_finite hfin
  refine ⟨
    { Ω := Unit
      μ := fun _ => 1
      sum_μ := by simp
      lifeA := fun _ => [a]
      lifeB := fun _ => b :: l
      crowd := fun _ => []
      crowd_role := by simp },
    fun _ => ?_, fun _ => ⟨by simp [hab], by simp⟩, ⟨(), by simp, List.prefix_refl _⟩⟩
  refine not_le.1 fun hle => hy ?_
  rw [Set.mem_ofPred_eq, ← twoPowNeg_coe]
  exact twoPowNeg_antitone hle

/-- **The same scenarios satisfy the hypothesis of condition 4** (audit check). The scenario of
`exists_scenario_siblingIncompressible` has `lifeB = f ∘ lifeA` for a computable `f` (a
constant map). So the hypothesis `∀ ω, S.lifeB ω = f (S.lifeA ω)` with `f` computable does not
single out Sleeping Beauty; only a bound on the complexity of `f` would, and none is stated in
this file. -/
theorem exists_scenario_siblingIncompressible_map
    (W' : CondPrefixMachine (WorldData α) (List α)) (n : ℕ) {a b : α} (hab : a ≠ b) :
    ∃ S : Scenario α, SiblingIncompressible W' S n ∧ S.Exclusive [a] ∧ S.Possible [a] ∧
      ∃ f : List α → List α, Computable f ∧ ∀ ω, S.lifeB ω = f (S.lifeA ω) := by
  have hfin : {y : List α | (2⁻¹ : ℝ≥0∞) ^ n ≤
      twoPowNeg ((W'.fix [(0, [a])]).KP y)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (W'.fix _).tsum_twoPowNeg_KP_le_one) (by simp)
  have : Nonempty α := ⟨a⟩
  obtain ⟨y, ⟨l, rfl⟩, hy⟩ :=
    (Set.infinite_range_of_injective (List.cons_injective (a := b))).exists_notMem_finite hfin
  refine ⟨
    { Ω := Unit
      μ := fun _ => 1
      sum_μ := by simp
      lifeA := fun _ => [a]
      lifeB := fun _ => b :: l
      crowd := fun _ => []
      crowd_role := by simp },
    fun _ => ?_, fun _ => ⟨by simp [hab], by simp⟩, ⟨(), by simp, List.prefix_refl _⟩,
    fun _ => b :: l, Computable.const _, fun _ => rfl⟩
  refine not_le.1 fun hle => hy ?_
  rw [Set.mem_ofPred_eq, ← twoPowNeg_coe]
  exact twoPowNeg_antitone hle

/-- **Incompressibility of the sibling does not separate the Sailor's Child from Sleeping
Beauty, in this model.** For every `n` there is a scenario whose sibling is `n`-incompressible
given the world without the sibling (for an optimal `W'`: no short program produces the
sibling's life), in which subject `A`'s credence in heads is `1/3` for one optimal machine and
`1/2` for another. The two machines are those of `exists_optimal_cred_eq_third` and
`exists_optimal_cred_eq_half`: they give the same values in every scenario, the ones with
`lifeB = f ∘ lifeA` included. The incompressibility hypothesis is not used in the proof: this
is the conjunction of `exists_scenario_siblingIncompressible` with the two machine theorems.
The reason is the encoding (`A` at position `0`) and shortest-program weights; see the module
doc, *Refuted* and *Assumed*. -/
theorem sailor_not_separated (W' : CondPrefixMachine (WorldData α) (List α)) (n : ℕ) {a b : α}
    (hab : a ≠ b) :
    ∃ S : Scenario α, SiblingIncompressible W' S n ∧ S.Exclusive [a] ∧ S.Possible [a] ∧
      (∃ W : CondPrefixMachine (WorldData α) ℕ, W.Optimal ∧ S.cred W [a] = 3⁻¹) ∧
      ∃ W : CondPrefixMachine (WorldData α) ℕ, W.Optimal ∧ S.cred W [a] = 2⁻¹ := by
  obtain ⟨S, hS, hex, hpos⟩ := exists_scenario_siblingIncompressible W' n hab
  obtain ⟨W₁, hW₁, h₁⟩ := exists_optimal_cred_eq_third α
  obtain ⟨W₂, hW₂, h₂⟩ := exists_optimal_cred_eq_half α
  exact ⟨S, hS, hex, hpos, ⟨W₁, hW₁, h₁ S _ hex hpos⟩, W₂, hW₂, h₂ S _ hex hpos⟩

end SOA.Problems.WorldReading

#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_selector_le
#print axioms SOA.Solomonoff.CondPrefixMachine.shortcut_optimal
#print axioms SOA.Problems.WorldReading.Scenario.mass_bounds
#print axioms SOA.Problems.WorldReading.exists_optimal_cred_eq_third
#print axioms SOA.Problems.WorldReading.exists_optimal_cred_eq_half
#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_worldT_le
#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_worldHA_le_of_map
#print axioms SOA.Problems.WorldReading.exists_scenario_siblingIncompressible
#print axioms SOA.Problems.WorldReading.sailor_not_separated
#print axioms SOA.Problems.WorldReading.cred_B_halfMachine
#print axioms SOA.Problems.WorldReading.le_cred_B_thirdMachine
#print axioms SOA.Solomonoff.CondPrefixMachine.Optimal.exists_K_zero_le
#print axioms SOA.Problems.WorldReading.exists_scenario_siblingIncompressible_map
