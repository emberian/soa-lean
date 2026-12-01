import SOA.FourWorld

/-!
# The sculpture argument (Armstrong, reply g4xSAciWb5fAYiF8r to Vanessa Kosoy)

Stuart's argument for the Sailor's Child thirder: "Suppose the Boston girlfriend is sterile;
then the Amsterdam Child still exists on all pairs except `(H, B)` … in the absence of
anthropic uncertainty, the sterileness of the Boston girlfriend is not relevant to the
Amsterdam child's probabilities." (§1.7.1 makes the same point with a sculpted ship model.)

We formalise it as an invariance principle on bridge *rules*. A rule (`Rule`) gives the
program weight of the observer at `r` as a function of the set of observers present; it
induces a bridge in any population (`Rule.bridge`). The original population is
`SOA.occupants`; in the `sculpted` population the place `B` never holds an observer.

* `SculptureInvariant ρ`: the `A`-observer's answer is the same in both populations.

## Main results

* `labelPost_sculpted`: in the sculpted population every rule that outputs a lone observer
  answers `1/3`. Hence `SculptureInvariant ρ → labelPost (ρ.bridge occupants) = 1/3`
  (`labelPost_eq_third_of_invariant`).
* (i) `slotRule_invariant`: the slot rule satisfies the principle (`1/3` both ways);
  `censusRule_not_invariant`: the census rule violates it (`1/2` with Boston's child, `1/3`
  with a sculpture).
* (ii) `post_eq_third_of_invariant`, `not_invariant_of_halfer`: the *unscoped* principle (applied
  to every `A`-only history) forces `1/3` for every such history, including Beauty after she
  sees her room label. **This is not Stuart's principle.** His is scoped: it applies "in the
  absence of anthropic uncertainty", and Figure-1 Beauty had that uncertainty before the label.
  So (ii) does not contradict him; it shows only that the scope is doing real work.
* (iii) `HasCounterpart K f h` is weight equality under `f`. It is §1.8 condition 4 with
  conditions 1–3 (both histories validate specialisations of one model whose variable is
  anthropic) and the complexity clause dropped, so it is much weaker than condition 4.
  `counterpart_of_halfer` shows a counterpart is *necessary* for a halfer answer under the
  restricted principle, not sufficient. `labelled_hasCounterpart` covers only `labelled`
  kernels, where both lives have equal weight; with unequal weights no map is a counterpart.

What this file supports: the sculpture principle distinguishes positional (slot) code from
census code, and under any *single* rule the restricted principle cannot give Beauty-after-label
1/2 while giving the Sailor's child 1/3 unless both have counterparts. The split therefore has
to come from choosing a different rule for each problem. In Stuart's account that choice is
made by which model the history validates.
-/

namespace SOA.Sculpture

/-- A bridge rule: the program weight of the observer at `r`, given the set of observers in
the world. Positional code ignores the set; census code normalises over it. -/
structure Rule where
  /-- `weight s r`: weight of the observer at `r` when the observers present are `s`. -/
  weight : Finset Side → Side → ℚ

/-- The bridge a rule induces in a population (`pop w` = the places holding an observer). -/
def Rule.bridge (ρ : Rule) (pop : World → Finset Side) : Bridge :=
  ⟨fun w r => if r ∈ pop w then ρ.weight (pop w) r else 0⟩

/-- Place `B` holds a non-observer (a sterile girlfriend, a ship model, nothing). The
`A`-observer exists in exactly the same worlds as before. -/
def sculpted (w : World) : Finset Side := (occupants w).filter (· = .A)

/-- **Sculpture invariance**: the `A`-observer's answer does not depend on whether the other
place holds an observer. -/
def SculptureInvariant (ρ : Rule) : Prop :=
  labelPost (ρ.bridge occupants) = labelPost (ρ.bridge sculpted)

/-- Fixed-address (slot) code: weight `1/2` on each place, whoever else exists. -/
def slotRule : Rule := ⟨fun _ _ => 1 / 2⟩

/-- Census code: pick uniformly among the observers present. -/
def censusRule : Rule := ⟨fun s _ => 1 / s.card⟩

theorem Rule.nonneg_bridge {ρ : Rule} (hρ : ∀ s r, 0 ≤ ρ.weight s r) (pop : World → Finset Side) :
    (ρ.bridge pop).Nonneg := fun w r => by
  simp only [Rule.bridge]
  split_ifs
  · exact hρ _ _
  · exact le_rfl

theorem sculpted_A (c : Coin) (g : Side) (hocc : occupied ⟨c, g⟩ .A) :
    sculpted ⟨c, g⟩ = {.A} := by
  cases c <;> cases g <;> simp_all [sculpted, occupants, occupied] <;> decide

/-- **With a sculpture every rule is a thirder.** The lone `A`-observer gets the same weight
`ρ {A} A` in all three worlds where she exists. -/
theorem labelPost_sculpted (ρ : Rule) (h : ρ.weight {.A} .A ≠ 0) :
    labelPost (ρ.bridge sculpted) = 1 / 3 := by
  have e : ∀ c g, occupied ⟨c, g⟩ .A → (ρ.bridge sculpted).sel ⟨c, g⟩ .A = ρ.weight {.A} .A :=
    fun c g hocc => by simp [Rule.bridge, sculpted_A c g hocc]
  simp only [labelPost, sHA, sTA, sTB]
  rw [e .H .A rfl, e .T .A trivial, e .T .B trivial]
  field_simp
  ring

/-- Under the principle, every rule that outputs a lone observer answers `1/3`. -/
theorem labelPost_eq_third_of_invariant {ρ : Rule} (hρ : SculptureInvariant ρ)
    (h : ρ.weight {.A} .A ≠ 0) : labelPost (ρ.bridge occupants) = 1 / 3 := by
  rw [hρ, labelPost_sculpted ρ h]

/-! ### (i) Slot satisfies the principle, census violates it -/

theorem labelPost_slotRule_occupants : labelPost (slotRule.bridge occupants) = 1 / 3 := by
  norm_num [labelPost, sHA, sTA, sTB, Rule.bridge, slotRule, occupants]

theorem slotRule_invariant : SculptureInvariant slotRule := by
  rw [SculptureInvariant, labelPost_slotRule_occupants, labelPost_sculpted _ (by
    norm_num [slotRule])]

/-- With Boston's child, census answers `1/2` (it is `SOA.census` on the relevant worlds). -/
theorem labelPost_censusRule_occupants : labelPost (censusRule.bridge occupants) = 1 / 2 := by
  norm_num [labelPost, sHA, sTA, sTB, Rule.bridge, censusRule, occupants, Side.card_eq]

theorem labelPost_censusRule_sculpted : labelPost (censusRule.bridge sculpted) = 1 / 3 :=
  labelPost_sculpted _ (by norm_num [censusRule])

theorem censusRule_not_invariant : ¬ SculptureInvariant censusRule := by
  rw [SculptureInvariant, labelPost_censusRule_occupants, labelPost_censusRule_sculpted]
  norm_num

/-! ### (ii) Applied to every history, the principle makes Beauty a thirder after the label -/

variable {Hist : Type}

/-- **The principle, applied uniformly, makes every `A`-only history thirder**: in particular
Beauty after she sees the label `A`, under every nonnegative rule that outputs a lone observer. -/
theorem post_eq_third_of_invariant {ρ : Rule} (hρ0 : ∀ s r, 0 ≤ ρ.weight s r)
    (hρ : SculptureInvariant ρ) (h1 : ρ.weight {.A} .A ≠ 0) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) {h : Hist} (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post (ρ.bridge occupants) K h = 1 / 3 := by
  rw [post_eq_labelPost_of_A_history (Rule.nonneg_bridge hρ0 _) hK h hB hA,
    labelPost_eq_third_of_invariant hρ h1]

/-- **The principle contradicts §1.6.1.** If a rule gives the halfer answer to some `A`-only
history (Beauty after the label), it violates sculpture invariance. -/
theorem not_invariant_of_halfer {ρ : Rule} (hρ0 : ∀ s r, 0 ≤ ρ.weight s r)
    (h1 : ρ.weight {.A} .A ≠ 0) {K : Side → Hist → ℚ} (hK : ∀ r h, 0 ≤ K r h) {h : Hist}
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hhalf : post (ρ.bridge occupants) K h = 1 / 2) :
    ¬ SculptureInvariant ρ := fun hρ => by
  rw [post_eq_third_of_invariant hρ0 hρ h1 hK hB hA] at hhalf
  norm_num at hhalf

/-- Beauty after the label, under census code, is the halfer of §1.6.1. -/
theorem post_censusRule_after_label {K : Side → Hist → ℚ} (hK : ∀ r h, 0 ≤ K r h) {h : Hist}
    (hB : K .B h = 0) (hA : K .A h ≠ 0) : post (censusRule.bridge occupants) K h = 1 / 2 := by
  rw [post_eq_labelPost_of_A_history (Rule.nonneg_bridge (fun s _ => by
    simp only [censusRule]; positivity) _) hK h hB hA, labelPost_censusRule_occupants]

/-! ### (iii) The exception and condition 4 -/

/-- The other observer has a counterpart of your history `h`: under the map `f`, a history of
the same weight. This is §1.8 condition 4 ("a function `f` mapping `h_A` to `h_B`") without its
clause "of low Kolmogorov complexity in `L`". -/
def HasCounterpart (K : Side → Hist → ℚ) (f : Hist → Hist) (h : Hist) : Prop :=
  K .B (f h) = K .A h

/-- **The principle with the post-anthropic exception**, for an admissible class `F` of maps
(Stuart: those of low complexity in `L`): for every `A`-only history without an admissible
counterpart, the answer is the sculpted answer. -/
def InvariantExcept (ρ : Rule) (F : Set (Hist → Hist)) (K : Side → Hist → ℚ) : Prop :=
  ∀ h, K .B h = 0 → K .A h ≠ 0 → (¬ ∃ f ∈ F, HasCounterpart K f h) →
    post (ρ.bridge occupants) K h = labelPost (ρ.bridge sculpted)

/-- Under the restricted principle every history without an admissible counterpart is
thirder. -/
theorem post_eq_third_unless {ρ : Rule} {F : Set (Hist → Hist)} {K : Side → Hist → ℚ}
    (hρ : InvariantExcept ρ F K) (h1 : ρ.weight {.A} .A ≠ 0) {h : Hist} (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (hno : ¬ ∃ f ∈ F, HasCounterpart K f h) :
    post (ρ.bridge occupants) K h = 1 / 3 := by
  rw [hρ h hB hA hno, labelPost_sculpted ρ h1]

/-- **A halfer answer needs the exception**: under the restricted principle, an `A`-only
history answered `1/2` (Beauty after the label, §1.6.1) has an admissible counterpart. -/
theorem counterpart_of_halfer {ρ : Rule} {F : Set (Hist → Hist)} {K : Side → Hist → ℚ}
    (hρ : InvariantExcept ρ F K) (h1 : ρ.weight {.A} .A ≠ 0) {h : Hist} (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (hhalf : post (ρ.bridge occupants) K h = 1 / 2) :
    ∃ f ∈ F, HasCounterpart K f h := by
  by_contra hno
  rw [post_eq_third_unless hρ h1 hB hA hno] at hhalf
  norm_num at hhalf

/-- A kernel whose histories end in a place label: the observer at `r` has history `(x, r)`
with weight `π x`. Beauty after seeing her plaque (`x` = her shared history before it) and the
Sailor's children with lives of equal weight (`x` = a life, `r` = its city) are both of this
form. -/
def labelled {X : Type} (π : X → ℚ) : Side → X × Side → ℚ :=
  fun r p => if p.2 = r then π p.1 else 0

/-- Swap the label. -/
def swapLabel {X : Type} (p : X × Side) : X × Side := (p.1, p.2.swap)

/-- **Condition 4 without the complexity clause holds for both problems.** In every labelled
kernel, swapping the label is a counterpart of every `A`-history. -/
theorem labelled_hasCounterpart {X : Type} (π : X → ℚ) (x : X) :
    HasCounterpart (labelled π) swapLabel (x, .A) := by
  simp [HasCounterpart, labelled, swapLabel, Side.swap]

/-- `SOA.divergentLives` (the Sailor's children of `SOA/FourWorld.lean`) is a labelled kernel. -/
theorem divergentLives_eq_labelled :
    divergentLives = labelled fun n : ℕ => 1 / ((n : ℚ) + 2) := by
  funext r p
  obtain ⟨n, r'⟩ := p
  simp only [divergentLives, labelled]
  by_cases h : r = r'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- So with all maps admissible the exception covers the Sailor's Child too, and the restricted
principle says nothing about it: the thirder verdict for the Sailor needs the swap to be
inadmissible for him and admissible for Beauty, i.e. the complexity clause in `L`. -/
theorem sailor_hasCounterpart (n : ℕ) :
    ∃ f ∈ (Set.univ : Set (ℕ × Side → ℕ × Side)), HasCounterpart divergentLives f (n, .A) :=
  ⟨swapLabel, trivial, divergentLives_eq_labelled ▸ labelled_hasCounterpart _ n⟩

/-! ### Instances -/

/-- Beauty after the label `A` under census code is halfer; so census code violates even the
restricted principle unless the label swap is admissible. -/
example : post (censusRule.bridge occupants) divergentLives (17, .A) = 1 / 2 :=
  post_censusRule_after_label (fun r p => by
    obtain ⟨n, r'⟩ := p; simp only [divergentLives]; split_ifs <;> positivity) rfl
    (divergentLives_self_ne_zero .A 17)

example : post (slotRule.bridge occupants) divergentLives (17, .A) = 1 / 3 :=
  post_eq_third_of_invariant (fun _ _ => by norm_num [slotRule]) slotRule_invariant
    (by norm_num [slotRule]) (fun r p => by
      obtain ⟨n, r'⟩ := p; simp only [divergentLives]; split_ifs <;> positivity) rfl
    (divergentLives_self_ne_zero .A 17)

end SOA.Sculpture
