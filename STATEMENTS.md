# Theorem and definition statements

Auto-extracted from the Lean sources (proofs omitted). Generated for external review of the *statements*.


## `SOA.lean`

```lean
theorem below quantifies over **all** kernels `K` and, where possible, over **all**
bridges. Stuart's Figures 1, 2 and 3 are three kernels: room label after model validation;
divergent Amsterdam and Boston childhoods; room label before validation. His "shedding of
counterfactual probability" along a history lives entirely in `K`.
```

```lean
/-- The fair coin of the experiment. -/
inductive Coin
  /-- Heads: one experimental observer. -/
  | H
  /-- Tails: two experimental observers. -/
  | T
  deriving DecidableEq, Repr
```

```lean
/-- Room `A`/`B` in Sleeping Beauty; Amsterdam/Boston in the Sailor's Child. -/
inductive Side
  /-- Room `A` / Amsterdam. -/
  | A
  /-- Room `B` / Boston. -/
  | B
  deriving DecidableEq, Repr
```

```lean
/-- Exchange the two places. -/
def Side.swap : Side → Side
  | .A => .B
  | .B => .A
```

```lean
/-- A world: the coin, and Stuart's independent fair auxiliary variable
(where heads-Beauty is created / which port comes first in the guide). -/
structure World where
  /-- The coin. -/
  coin : Coin
  /-- The auxiliary fair variable: where heads-Beauty is (which port comes first). -/
  aux : Side
  deriving DecidableEq, Repr
```

```lean
/-- Is there an experimental observer at `r` in world `w`? -/
def occupied (w : World) (r : Side) : Prop :=
  match w.coin with
  | .H => w.aux = r
  | .T => True
```

```lean
/-- A bridge rule: the weight with which programs, having generated world `w`, output the
stream of the observer at `r`. Only its values on occupied places matter. -/
structure Bridge where
  /-- `sel w r`: program weight for "in world `w`, output the stream of the observer at `r`". -/
  sel : World → Side → ℚ
```

```lean
/-- Weight of world `w` together with the experimental history `h`. Prior `1/4` per world. -/
def weight (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (w : World) : ℚ :=
  (1 / 4) * ((if occupied w .A then b.sel w .A * K .A h else 0) +
             (if occupied w .B then b.sel w .B * K .B h else 0))
```

```lean
/-- Joint weight of heads and the history `h`. -/
def massH (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  weight b K h ⟨.H, .A⟩ + weight b K h ⟨.H, .B⟩
```

```lean
/-- Joint weight of tails and the history `h`. -/
def massT (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  weight b K h ⟨.T, .A⟩ + weight b K h ⟨.T, .B⟩
```

```lean
/-- `P_L(h)` restricted to this family of programs. -/
def likelihood (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  massH b K h + massT b K h
```

```lean
/-- `P(coin = H | h)`, i.e. `P_L(h · "Heads") / P_L(h)` for a later reveal of the coin. -/
def post (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) : ℚ :=
  massH b K h / likelihood b K h
```

```lean
/-- Bridge weight for the `A`-observer in the heads world where heads-Beauty is at `A`. -/
def sHA (b : Bridge) : ℚ := b.sel ⟨.H, .A⟩ .A
```

```lean
/-- Bridge weight for the `A`-observer in the tails world with auxiliary variable `A`. -/
def sTA (b : Bridge) : ℚ := b.sel ⟨.T, .A⟩ .A
```

```lean
/-- Bridge weight for the `A`-observer in the tails world with auxiliary variable `B`. -/
def sTB (b : Bridge) : ℚ := b.sel ⟨.T, .B⟩ .A
```

```lean
/-- `P(H | "I am the A-observer")`, with no life history at all. -/
def labelPost (b : Bridge) : ℚ := sHA b / (sHA b + sTA b + sTB b)
```

```lean
/-- **Master formula.** For any history `h` that only the `A`-observer can have (the room
plaque says `A`; or a whole Amsterdam childhood), under any kernel `K`, the posterior on
heads is fixed by the bridge alone. -/
theorem post_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post b K h = labelPost b
```

```lean
/-- **Figures 1, 2 and 3 are the same problem under any one bridge.** Two `A`-only
histories, under two different life kernels (late room label, early room label, divergent
Amsterdam and Boston childhoods, validation early or late), give the same posterior. -/
theorem history_irrelevant (b : Bridge)
    {H₁ H₂ : Type} (K₁ : Side → H₁ → ℚ) (K₂ : Side → H₂ → ℚ) (h₁ : H₁) (h₂ : H₂)
    (hB₁ : K₁ .B h₁ = 0) (hA₁ : K₁ .A h₁ ≠ 0)
    (hB₂ : K₂ .B h₂ = 0) (hA₂ : K₂ .A h₂ ≠ 0) :
    post b K₁ h₁ = post b K₂ h₂
```

```lean
/-- Mirror the whole problem: swap the auxiliary variable and the two places. -/
def Bridge.Symmetric (b : Bridge) : Prop :=
  ∀ c s r, b.sel ⟨c, s.swap⟩ r.swap = b.sel ⟨c, s⟩ r
```

```lean
/-- Before the plaque the two observers' histories coincide (`K A h = K B h`). -/
theorem post_of_shared_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h =
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B) /
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .A⟩ .B
        + b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .B⟩ .B)
```

```lean
/-- **Stuart's §1.8, done by the formalism.** For a symmetric bridge, learning the room
label (early or late) leaves `P(H)` exactly where it was before the label. -/
theorem pre_eq_post_of_symmetric (b : Bridge) (hs : b.Symmetric)
    (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h = labelPost b
```

```lean
theorem halfer_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 2 ↔ sHA b = sTA b + sTB b
```

```lean
theorem thirder_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 3 ↔ 2 * sHA b = sTA b + sTB b
```

```lean
/-- Slot bridge: spend one bit naming a room (city); output its occupant, halt if empty.
This is Stuart's §1.7.1 reasoning ("the very existence of the Amsterdam child rules
out `(H,B)`; the remaining pairs are equiprobable"). -/
def slot : Bridge := ⟨fun _ _ => 1 / 2⟩
```

```lean
/-- Census bridge: list the experimental subjects who exist, pick one uniformly. This is
Stuart's §1.6.1 reasoning (`1/4` on each of the four (coin, room) pairs). -/
def census : Bridge := ⟨fun w _ => match w.coin with | .H => 1 | .T => 1 / 2⟩
```

```lean
/-- Census over the subjects plus `n` bystanders who never share the subjects' histories. -/
def censusAmong (n : ℕ) : Bridge :=
  ⟨fun w _ => match w.coin with | .H => 1 / ((n : ℚ) + 1) | .T => 1 / ((n : ℚ) + 2)⟩
```

```lean
/-- Any bridge whose weight does not depend on who exists (fixed addresses, halting when an
address is empty, among any number of addresses) is a thirder. -/
theorem const_post (c : ℚ) (hc : c ≠ 0) : labelPost ⟨fun _ _ => c⟩ = 1 / 3
```

```lean
theorem slot_post : labelPost slot = 1 / 3 := const_post _ (by norm_num)
```

```lean
theorem census_post : labelPost census = 1 / 2
```

```lean
theorem censusAmong_post (n : ℕ) :
    labelPost (censusAmong n) = ((n : ℚ) + 2) / (3 * n + 4)
```

```lean
/-- Its distance from `1/3` is exactly `2 / (3(3n+4))`. At `n = 0` it is `1/2`. -/
theorem censusAmong_gap (n : ℕ) :
    labelPost (censusAmong n) - 1 / 3 = 2 / (3 * (3 * n + 4))
```

```lean
theorem slot_symmetric : slot.Symmetric := fun _ _ _ => rfl
```

```lean
theorem census_symmetric : census.Symmetric := fun _ _ _ => rfl
```

```lean
theorem censusAmong_symmetric (n : ℕ) : (censusAmong n).Symmetric := fun _ _ _ => rfl
```

```lean
/-- **Validation cannot decide between the slot and the census bridge.** For every
`A`-only history under every kernel, the slot bridge's likelihood is exactly `3/4` of the
census bridge's. A lifetime of observation (validation included) multiplies both by the
same factor. -/
theorem bridge_evidence_bounded (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    likelihood slot K h / likelihood census K h = 3 / 4
```

```lean
/-- The same ratio before the label. Both bridges see the same observer's stream; they
differ only in how much weight the slot bridge spends on empty rooms, which is fixed by the
setup. So "validation", however long, never moves the odds between them. -/
theorem bridge_evidence_shared (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    likelihood slot K h / likelihood census K h = 3 / 4
```

```lean
/-- `P_L` sums over bridges: a mixture with program weights `a` (slot-like code) and `c`
(census-like code) is again a bridge. -/
def mix (a c : ℚ) (b₁ b₂ : Bridge) : Bridge := ⟨fun w r => a * b₁.sel w r + c * b₂.sel w r⟩
```

```lean
/-- **The answer is a property of `L`.** Under the slot/census mixture, `P(H | A)` is
`(a + 2c)/(3a + 4c)`: anything between `1/3` and `1/2`, set by the relative description
lengths of the two kinds of bridge code. -/
theorem mix_slot_census_post (a c : ℚ) (_ha : 0 ≤ a) (hc : 0 ≤ c) (hac : 0 < a + c) :
    labelPost (mix a c slot census) = (a + 2 * c) / (3 * a + 4 * c)
```

```lean
/-- A concrete kernel in which the histories really diverge: each observer's life is a
`Nat`-coded sequence that only it can produce, with arbitrary positive weights. -/
def divergentLives : Side → ℕ × Side → ℚ
  | r, (n, r') => if r = r' then 1 / ((n : ℚ) + 2) else 0
```

```lean
theorem divergentLives_other (n : ℕ) : divergentLives .B (n, .A) = 0 := rfl
```

```lean
theorem divergentLives_self_ne_zero (r : Side) (n : ℕ) : divergentLives r (n, r) ≠ 0
```

```lean
/-- A kernel for the time before the label: both observers share every history. -/
def sharedLife : Side → ℕ → ℚ := fun _ n => 1 / ((n : ℚ) + 2)
```


## `SOA/General.lean`

```lean
class `R`
  is **exactly SSA with reference class `R`**, for every `R`; `census_total` is the
  substantive fact behind it (the census hands out total weight one in every world).
* `mixture_exclusive`: `P_L` sums over bridges, so the SOA answer is
  `Σ aᵢ ∫⁻_E selᵢ / Σ aᵢ Zᵢ`, with `Zᵢ = ∫⁻ selᵢ(·, o)`. That is an average of the SSA and SIA
  answers, weighted by description length (`aᵢ`) times an evidence factor `Zᵢ` that is the
  same for every `o`-only history. Experience after one becomes distinguishable cannot
  move the weights.
* `dilutedBy_tendsto_sia`: SSA with a reference class diluted by bystanders tends to SIA as
  the bystander counts grow, when the counts in different worlds differ by amounts that stay
  bounded (count `a k + d w`); `diluted_tendsto_sia` is the case of equal counts.
  `dilutedBy_heads_only_not_sia` and `dilutedBy_proportional_not_sia` show that the condition
  cannot be dropped: bystanders in heads worlds only give limit `0`, and counts `k` versus
  `2k + 1` (both tending to infinity uniformly) give `2/3`, while SIA gives `1/2`.
```

```lean
/-- A bridge rule: program weight for "given world `w`, output observer `o`'s stream". -/
structure Bridge (W O : Type*) where
  sel : W → O → ℝ≥0∞
```

```lean
/-- `P_L`-weight of: the world lies in `E`, and the output stream begins with `h`. -/
noncomputable def joint [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * K o h ∂μ
```

```lean
/-- `P(world ∈ E | h)`. -/
noncomputable def post [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  joint μ b K h E / joint μ b K h Set.univ
```

```lean
/-- The posterior from the bare fact "I am observer `o`", with no life history. -/
noncomputable def labelPost [MeasurableSpace W]
    (μ : Measure W) (b : Bridge W O) (o : O) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, b.sel w o ∂μ) / ∫⁻ w, b.sel w o ∂μ
```

```lean
/-- `h` is a history that only `o` can have. -/
def Exclusive (K : O → H → ℝ≥0∞) (o : O) (h : H) : Prop :=
  (∀ o', o' ≠ o → K o' h = 0) ∧ K o h ≠ 0 ∧ K o h ≠ ∞
```

```lean
theorem joint_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    joint μ b K h E = (∫⁻ w in E, b.sel w o ∂μ) * K o h
```

```lean
/-- **Life history cancels.** -/
theorem post_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    post μ b K h E = labelPost μ b o E
```

```lean
/-- **Timing of validation, divergence of lives: irrelevant.** -/
theorem history_irrelevant [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) {H₁ H₂ : Type*}
    (K₁ : O → H₁ → ℝ≥0∞) (K₂ : O → H₂ → ℝ≥0∞) (o : O) (h₁ : H₁) (h₂ : H₂)
    (hx₁ : Exclusive K₁ o h₁) (hx₂ : Exclusive K₂ o h₂) (E : Set W) :
    post μ b K₁ h₁ E = post μ b K₂ h₂ E
```

```lean
/-- SIA for an exclusive history: weight each world by the number of observers with that
history, i.e. by whether `o` exists. -/
noncomputable def siaPost [MeasurableSpace W]
    (μ : Measure W) (alive : W → O → Prop) (o : O) (E : Set W) :
    ℝ≥0∞ :=
  μ (E ∩ {w | alive w o}) / μ {w | alive w o}
```

```lean
/-- Fixed-address bridge: weight `c` on every observer who exists (halt on empty addresses). -/
noncomputable def addressBridge (alive : W → O → Prop) [∀ w o, Decidable (alive w o)]
    (c : ℝ≥0∞) : Bridge W O :=
  ⟨fun w o => if alive w o then c else 0⟩
```

```lean
theorem sia_bridge [MeasurableSpace W]
    (μ : Measure W) (alive : W → O → Prop) [∀ w o, Decidable (alive w o)]
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ∞) (o : O) (hm : MeasurableSet {w | alive w o})
    (E : Set W) (hE : MeasurableSet E) :
    labelPost μ (addressBridge alive c) o E = siaPost μ alive o E
```

```lean
/-- SSA with reference class `R` for an exclusive history: within each world, split the
world's weight evenly over `R w`. -/
noncomputable def ssaPost [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (o : O) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ) /
    ∫⁻ w, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ
```

```lean
/-- Census bridge on reference class `R`: list `R w`, choose a member uniformly. -/
noncomputable def censusBridge [DecidableEq O] (R : W → Finset O) : Bridge W O :=
  ⟨fun w o => if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
/-- Every SSA reference class is a bridge: the census bridge on `R` *is* SSA(`R`).
Together with `sia_bridge`: each bridge program inside `P_L` implements one classical
theory, so choosing the bridge is choosing the theory. -/
theorem ssa_bridge [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (o : O) (E : Set W) :
    labelPost μ (censusBridge R) o E = ssaPost μ R o E := rfl
```

```lean
/-- A bridge census over `R` gives the census-bridge weight `1/|R w|` only to members, and the
total weight it hands out in each world is exactly one whenever `R w` is nonempty. That
normalisation is what makes it SSA, and it is the only difference from `addressBridge`. -/
theorem census_total [Fintype O] [DecidableEq O] (R : W → Finset O) (w : W) (hne : (R w).Nonempty) :
    ∑ o, (censusBridge R).sel w o = 1
```

```lean
/-- The mixture of bridges with program weights `a i` (`≈ 2^{-K(bridge i)}`). -/
noncomputable def mix {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) (b : ι → Bridge W O) :
    Bridge W O :=
  ⟨fun w o => ∑ i, a i * (b i).sel w o⟩
```

```lean
/-- **SOA's answer is a description-length-weighted average of SSA/SIA answers.** For any
history only `o` can have, the posterior is `Σ aᵢ·∫⁻_E selᵢ / Σ aᵢ·Zᵢ`. The bridge weights
`aᵢ·Zᵢ` do not depend on the history: no experience after it becomes distinguishable,
validation included, can shift them. -/
theorem mixture_exclusive [MeasurableSpace W] [Fintype O] {ι : Type*} [Fintype ι]
    (μ : Measure W) (a : ι → ℝ≥0∞)
    (b : ι → Bridge W O) (o : O) (hb : ∀ i, Measurable fun w => (b i).sel w o)
    (K : O → H → ℝ≥0∞) (h : H) (hx : Exclusive K o h) (E : Set W) :
    post μ (mix a b) K h E =
      (∑ i, a i * ∫⁻ w in E, (b i).sel w o ∂μ) / ∑ i, a i * ∫⁻ w, (b i).sel w o ∂μ
```

```lean
class is SIA -/
```

```lean
/-- Census over the subjects `S w` plus `n` bystanders who never share their history. -/
noncomputable def diluted [DecidableEq O] (S : W → Finset O) (n : ℕ) : Bridge W O :=
  ⟨fun w o => if o ∈ S w then (((S w).card + n : ℕ) : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
lemma nat_mul_inv_add (c n : ℕ) (hn : n ≠ 0) :
    (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹ = (1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)⁻¹
```

```lean
lemma tendsto_nat_mul_inv_add (c : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 1)
```

```lean
/-- Census over the subjects `S w` plus `n w` bystanders who never share their history; the
number of bystanders may depend on the world. -/
noncomputable def dilutedBy [DecidableEq O] (S : W → Finset O) (n : W → ℕ) : Bridge W O :=
  ⟨fun w o => if o ∈ S w then (((S w).card + n w : ℕ) : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
theorem diluted_eq_dilutedBy [DecidableEq O] (S : W → Finset O) (n : ℕ) :
    diluted S n = dilutedBy S fun _ => n := rfl
```

```lean
/-- **SSA → SIA under dilution, with world-dependent bystander counts.** In world `w` at stage
`k` there are `a k + d w` bystanders: a common count `a k → ∞` plus an arbitrary
world-dependent offset `d w` that does not grow with `k`. Then the SSA answer for an exclusive
history tends to the SIA answer, for every finite world measure.

The condition is that the counts become *relatively* equal across worlds, not merely large:
`dilutedBy_proportional_not_sia` has bystander counts `k` and `2k + 1` (both `→ ∞` uniformly)
and limit `2/3 ≠ 1/2`, and `dilutedBy_heads_only_not_sia` puts bystanders in heads worlds
only (limit `0`). -/
theorem dilutedBy_tendsto_sia [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) [IsFiniteMeasure μ] (S : W → Finset O) (o : O)
    (hm : MeasurableSet {w | o ∈ S w}) (hcard : Measurable fun w => (S w).card)
    (a : ℕ → ℕ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop) (d : W → ℕ) (hd : Measurable d)
    (E : Set W) (hpos : μ {w | o ∈ S w} ≠ 0) :
    Filter.Tendsto (fun k => labelPost μ (dilutedBy S fun w => a k + d w) o E) Filter.atTop
      (nhds (siaPost μ (fun w o => o ∈ S w) o E))
```

```lean
/-- **SSA → SIA under dilution.** Put any number of subjects per world (`S w`) among `n`
bystanders whose histories differ from theirs. As `n → ∞` the SSA answer for an exclusive
history tends to the SIA answer, for every world measure. This is why an experiment that
programs cannot pick out more cheaply than "an observer somewhere in the cosmos" gives
thirder answers, whatever the history graph looks like. The bystander count may also depend
on the world: `dilutedBy_tendsto_sia`. -/
theorem diluted_tendsto_sia [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) [IsFiniteMeasure μ] (S : W → Finset O) (o : O)
    (hm : MeasurableSet {w | o ∈ S w}) (hcard : Measurable fun w => (S w).card)
    (E : Set W) (hpos : μ {w | o ∈ S w} ≠ 0) :
    Filter.Tendsto (fun n => labelPost μ (diluted S n) o E) Filter.atTop
      (nhds (siaPost μ (fun w o => o ∈ S w) o E))
```

```lean
/-- The SIA answer in the two-world model is `1/2`. -/
theorem siaPost_bool :
    siaPost Measure.count (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) ()
      {true} = 2⁻¹
```

```lean
/-- In the two-world model the posterior on heads is `sel true / (sel true + sel false)`. -/
theorem labelPost_bool (b : Bridge Bool Unit) :
    labelPost Measure.count b () {true} = b.sel true () / (b.sel true () + b.sel false ())
```

```lean
/-- Bystanders in heads worlds only (`k` of them): the SSA answer tends to `0`, not to SIA's
`1/2`. -/
theorem dilutedBy_heads_only_not_sia :
    Filter.Tendsto (fun k : ℕ => labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit)) fun w => bif w then k else 0)
        () {true}) Filter.atTop (nhds 0) ∧
      siaPost Measure.count (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) ()
        {true} ≠ 0
```

```lean
/-- Bystander counts `k` in heads worlds and `2k + 1` in tails worlds: both go to infinity
uniformly, yet the SSA answer is `(1 + 2⁻¹)⁻¹ = 2/3` at every stage, not SIA's `1/2`. -/
theorem dilutedBy_proportional_not_sia (k : ℕ) :
    labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit))
          fun w => bif w then k else 2 * k + 1) () {true} = (1 + 2⁻¹)⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ siaPost Measure.count
        (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) () {true}
```


## `SOA/ContentAddressed.lean`

```lean
class `R` is SSA(`R`) for every history.
* `post_predCensus`: a **predicate census** ("pick uniformly among observers whose stream
  satisfies `φ`") is SSA with reference class `select P φ`; `post_censusTarget` is the case
  `φ = startsWith g`, SSA over "observers sharing my history up to `g`".
* `post_predHalt`, `post_haltTarget`: the **halting** version ("name an observer, output it if
  its stream satisfies `φ`, else halt") is SIA, for every history whose continuations satisfy `φ`.
* `post_firstTarget_self`: "output the first observer with history `g`" is existential
  (non-indexical) conditioning at `h = g`.
* `post_censusMix`: under a mixture of census bridges with program weights `a i`, bridge `i`
  enters with weight `a i * evidence (R i) h`, and **the evidence depends on `h`**.
```

```lean
/-- Who is alive in each world, and the full stream of observations of each observer. -/
structure Population (W O α : Type*) where
  /-- `alive w o`: observer `o` exists in world `w`. -/
  alive : W → O → Bool
  /-- The stream observer `o` receives in world `w`. -/
  stream : W → O → List α
```

```lean
/-- The observers alive in `w` whose stream satisfies the predicate `φ`. -/
def select (P : Population W O α) (φ : List α → Bool) (w : W) : Finset O :=
  Finset.univ.filter fun o => P.alive w o = true ∧ φ (P.stream w o) = true
```

```lean
/-- The predicate "the stream begins with `g`". -/
def startsWith [DecidableEq α] (g : List α) (s : List α) : Bool := decide (g <+: s)
```

```lean
/-- The observers alive in `w` whose stream begins with `g`. -/
def matching [DecidableEq α] (P : Population W O α) (g : List α) (w : W) : Finset O :=
  select P (startsWith g) w
```

```lean
theorem mem_select {P : Population W O α} {φ : List α → Bool} {w : W} {o : O} :
    o ∈ select P φ w ↔ P.alive w o = true ∧ φ (P.stream w o) = true
```

```lean
theorem mem_matching [DecidableEq α] {P : Population W O α} {g : List α} {w : W} {o : O} :
    o ∈ matching P g w ↔ P.alive w o = true ∧ g <+: P.stream w o
```

```lean
/-- If every stream beginning with `h` satisfies `φ`, the observers with history `h` are among
those selected by `φ`. -/
theorem matching_subset_select [DecidableEq α] {P : Population W O α} {φ : List α → Bool}
    {h : List α} (hφ : ∀ s, h <+: s → φ s = true) (w : W) :
    matching P h w ⊆ select P φ w := fun _ ho => by
  rw [mem_matching] at ho
  rw [mem_select]
  exact ⟨ho.1, hφ _ ho.2⟩
```

```lean
/-- `Σ_o [o ∈ A]·c·[o ∈ B] = |A ∩ B|·c`. -/
theorem sum_ite_mem_mul_ite_mem (A B : Finset O) (c : ℝ≥0∞) :
    ∑ o, (if o ∈ A then c else 0) * (if o ∈ B then 1 else 0) = ((A ∩ B).card : ℝ≥0∞) * c
```

```lean
/-- SSA weight of world `w` for history `h` with reference class `R`: the fraction of `R w`
that is alive with history `h`. -/
noncomputable def ssaWeight (P : Population W O α) (R : W → Finset O) (h : List α) (w : W) :
    ℝ≥0∞ :=
  ((R w ∩ matching P h w).card : ℝ≥0∞) * ((R w).card : ℝ≥0∞)⁻¹
```

```lean
/-- Counting form of the SSA weight of a predicate reference class. -/
theorem ssaWeight_select (P : Population W O α) (φ : List α → Bool) (h : List α) (w : W) :
    ssaWeight P (select P φ) h w =
      ((∑ o, if P.alive w o = true ∧ φ (P.stream w o) = true ∧ h <+: P.stream w o then 1 else 0
        : ℕ) : ℝ≥0∞) *
      ((∑ o, if P.alive w o = true ∧ φ (P.stream w o) = true then 1 else 0 : ℕ) : ℝ≥0∞)⁻¹
```

```lean
theorem select_inter_matching (P : Population W O α) (φ : List α → Bool) (h : List α) (w : W) :
    select P φ w ∩ matching P h w = select P (fun s => φ s && startsWith h s) w
```

```lean
/-- **Predicate census bridge**: list the observers whose stream satisfies `φ`, pick one
uniformly. Its program weight is `≈ 2^{-K(φ)}`. -/
noncomputable def predCensus (P : Population W O α) (φ : List α → Bool) : Bridge W O :=
  censusBridge (select P φ)
```

```lean
/-- **Predicate halting bridge**: name an observer, output its stream if it satisfies `φ`,
otherwise halt. -/
def predHalt (P : Population W O α) (φ : List α → Bool) : Bridge W O :=
  ⟨fun w o => if o ∈ select P φ w then 1 else 0⟩
```

```lean
/-- Content target `g`: census over the observers whose stream begins with `g`. -/
noncomputable def censusTarget (P : Population W O α) (g : List α) : Bridge W O :=
  predCensus P (startsWith g)
```

```lean
/-- Orbit target (Stuart's §1.8 condition 4 with `g' = f g`): census over observers whose stream
begins with `g` or with `g'`. -/
noncomputable def orbitTarget (P : Population W O α) (g g' : List α) : Bridge W O :=
  predCensus P fun s => startsWith g s || startsWith g' s
```

```lean
/-- Output the first (in a fixed order) observer whose stream begins with `g`. -/
def firstTarget [LinearOrder O] (P : Population W O α) (g : List α) : Bridge W O :=
  ⟨fun w o => if (matching P g w).min = o then 1 else 0⟩
```

```lean
/-- `P_L`-weight of: the world lies in `E` and the output stream begins with `h`. Bridge
weight on an observer who is not alive, or whose stream does not begin with `h`, is lost. -/
noncomputable def joint (μ : Measure W) (P : Population W O α) (b : Bridge W O) (h : List α)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * (if o ∈ matching P h w then 1 else 0) ∂μ
```

```lean
/-- `P(world ∈ E | the stream begins with h)`. -/
noncomputable def post (μ : Measure W) (P : Population W O α) (b : Bridge W O) (h : List α)
    (E : Set W) : ℝ≥0∞ :=
  joint μ P b h E / joint μ P b h Set.univ
```

```lean
/-- SSA posterior with reference class `R`. -/
noncomputable def ssaPost (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, ssaWeight P R h w ∂μ) / ∫⁻ w, ssaWeight P R h w ∂μ
```

```lean
/-- SIA posterior: weight each world by the number of observers with history `h`. -/
noncomputable def siaPost (μ : Measure W) (P : Population W O α) (h : List α) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, ((matching P h w).card : ℝ≥0∞) ∂μ) / ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ
```

```lean
/-- Existential (non-indexical) posterior: condition on "somebody has history `h`". -/
noncomputable def existPost (μ : Measure W) (P : Population W O α) (h : List α) (E : Set W) :
    ℝ≥0∞ :=
  μ (E ∩ {w | (matching P h w).Nonempty}) / μ {w | (matching P h w).Nonempty}
```

```lean
/-- **A census over any reference class is SSA** with that reference class, for any history. -/
theorem post_censusBridge (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) (E : Set W) :
    post μ P (censusBridge R) h E = ssaPost μ P R h E
```

```lean
/-- **A predicate census bridge is SSA with reference class "observers whose stream satisfies
`φ`".** -/
theorem post_predCensus (μ : Measure W) (P : Population W O α) (φ : List α → Bool) (h : List α)
    (E : Set W) :
    post μ P (predCensus P φ) h E = ssaPost μ P (select P φ) h E
```

```lean
/-- **A predicate halting bridge is SIA** for every history all of whose continuations satisfy
`φ`. -/
theorem post_predHalt (μ : Measure W) (P : Population W O α) {φ : List α → Bool} {h : List α}
    (hφ : ∀ s, h <+: s → φ s = true) (E : Set W) :
    post μ P (predHalt P φ) h E = siaPost μ P h E
```

```lean
/-- A content target `g` followed by a halt, for a history `h` extending `g`, is SIA. -/
theorem post_haltTarget (μ : Measure W) (P : Population W O α) {g h : List α} (hg : g <+: h)
    (E : Set W) :
    post μ P (predHalt P (startsWith g)) h E = siaPost μ P h E
```

```lean
/-- **The first-match content-addressed bridge is existential conditioning** at its own
target: the world counts once if anybody has history `g`, however many do. -/
theorem post_firstTarget_self [LinearOrder O] (μ : Measure W) (P : Population W O α)
    (g : List α) (E : Set W) (hS : MeasurableSet {w | (matching P g w).Nonempty}) :
    post μ P (firstTarget P g) g E = existPost μ P g E
```

```lean
/-- The evidence that history `h` gives a census bridge with reference class `R`
(its likelihood for `h`). -/
noncomputable def evidence (μ : Measure W) (P : Population W O α) (R : W → Finset O)
    (h : List α) : ℝ≥0∞ :=
  ∫⁻ w, ssaWeight P R h w ∂μ
```

```lean
/-- `P_L` sums over census bridges on reference classes `R i` (targets, orbits, predicates)
with program weights `a i ≈ 2^{-K(i)}`. -/
noncomputable def censusMix {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) (R : ι → W → Finset O) :
    Bridge W O :=
  General.mix a fun i => censusBridge (R i)
```

```lean
/-- **The posterior under a mixture of census bridges.** Bridge `i` enters with weight
`a i` times its evidence for `h`; unlike `General.mixture_exclusive`, that evidence depends
on `h`. -/
theorem post_censusMix {ι : Type*} [Fintype ι] (μ : Measure W) (P : Population W O α)
    (a : ι → ℝ≥0∞) (R : ι → W → Finset O) (h : List α)
    (hm : ∀ i, Measurable (ssaWeight P (R i) h)) (E : Set W) :
    post μ P (censusMix a R) h E =
      (∑ i, a i * ∫⁻ w in E, ssaWeight P (R i) h w ∂μ) / ∑ i, a i * evidence μ P (R i) h
```

```lean
/-- The four worlds. -/
abbrev World := Bool × Bool
```

```lean
/-- Uniform prior on the four worlds. -/
noncomputable def prior : Measure World := (4 : ℝ≥0∞)⁻¹ • Measure.count
```

```lean
/-- The event "the coin landed heads". -/
def headsEv : Set World := {w | w.1 = true}
```

```lean
theorem setLIntegral_prior (f : World → ℝ≥0∞) (E : Set World) :
    ∫⁻ w in E, f w ∂prior = 4⁻¹ * ∑ w, E.indicator f w
```

```lean
theorem lintegral_prior (f : World → ℝ≥0∞) : ∫⁻ w, f w ∂prior = 4⁻¹ * ∑ w, f w
```

```lean
/-- The posterior on heads for a world weighting `f`. -/
theorem post_heads (f : World → ℝ≥0∞) :
    (∫⁻ w in headsEv, f w ∂prior) / ∫⁻ w, f w ∂prior =
      (f (true, true) + f (true, false)) /
        (f (true, true) + f (true, false) + (f (false, true) + f (false, false)))
```

```lean
/-- Symbols: a validation step, a room plaque / city of childhood, being told who your father
is, and a bystander's unrelated life. -/
inductive Signal
  /-- A step of the model-validating history, the same for every experimental subject. -/
  | validate
  /-- The room plaque (Beauty) or the city of childhood (Sailor's child); `true` is `A`. -/
  | room (r : Bool)
  /-- "Your father is sailor #ID". -/
  | told
  /-- A bystander's life, unrelated to the experiment. -/
  | elsewhere
  deriving DecidableEq
```

```lean
/-- Observers: the two experimental places and `n` bystanders. -/
abbrev Agent (n : ℕ) := Bool ⊕ Fin n
```

```lean
/-- Who exists: on tails both places are occupied, on heads only the heads-room. -/
def aliveIn (n : ℕ) (w : World) : Agent n → Bool
  | .inl r => !w.1 || (w.2 == r)
  | .inr _ => true
```

```lean
/-- The population whose experimental observer at place `r` lives `life r`. -/
def population (n : ℕ) (life : Bool → List Signal) : Population World (Agent n) Signal :=
  ⟨aliveIn n, fun _ o => match o with
    | .inl r => life r
    | .inr _ => [Signal.elsewhere]⟩
```

```lean
/-- Figure 1: validation, then the room label. -/
def lateLife (r : Bool) : List Signal := [Signal.validate, Signal.room r]
```

```lean
/-- Figure 3 / the Sailor's child: the place first, then validation. -/
def earlyLife (r : Bool) : List Signal := [Signal.room r, Signal.validate]
```

```lean
/-- The Sailor's child who is told "your father is sailor #ID" before validating. -/
def toldLife (r : Bool) : List Signal := [Signal.room r, Signal.told, Signal.validate]
```

```lean
/-- Counting the observers a predicate selects in the four-world population. -/
theorem card_select_population (n : ℕ) (life : Bool → List Signal) (φ : List Signal → Bool)
    (w : World) :
    (select (population n life) φ w).card =
      (if aliveIn n w (.inl true) = true ∧ φ (life true) = true then 1 else 0) +
      (if aliveIn n w (.inl false) = true ∧ φ (life false) = true then 1 else 0) +
      (if φ [Signal.elsewhere] = true then n else 0)
```

```lean
/-- The SSA weight of a predicate reference class in the four-world population. -/
theorem ssaWeight_population (n : ℕ) (life : Bool → List Signal) (φ : List Signal → Bool)
    (h : List Signal) (w : World) :
    ssaWeight (population n life) (select (population n life) φ) h w =
      ((select (population n life) (fun s => φ s && startsWith h s) w).card : ℝ≥0∞) *
        ((select (population n life) φ w).card : ℝ≥0∞)⁻¹
```

```lean
theorem inv_four_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹
```

```lean
/-- The arithmetic shared by the orbit and "told" mixtures. -/
theorem orbit_algebra (a b : ℝ≥0∞) :
    (a * 4⁻¹ + b * 4⁻¹) /
        (a * (4⁻¹ * (1 + (1 + 1))) + b * (4⁻¹ * (1 + ((1 + 1)⁻¹ + (1 + 1)⁻¹)))) =
      (a + b) / (3 * a + 2 * b)
```

```lean
/-- `(a + b)/(3a + 2b) ≤ 2/5` when `b ≤ a < ∞`. -/
theorem frac_le_two_fifths (a b : ℝ≥0∞) (hb : b ≤ a) (ha : a ≠ ⊤) :
    (a + b) / (3 * a + 2 * b) ≤ 2 / 5
```

```lean
/-- Late-label Beauty, target = the shared pre-label history: **halfer**. -/
theorem lateBeauty_shared :
    post prior (population n lateLife) (censusTarget (population n lateLife) [Signal.validate])
      (lateLife true) headsEv = 2⁻¹
```

```lean
/-- Late-label Beauty, target = the full room-`A` history: **thirder**. -/
theorem lateBeauty_full :
    post prior (population n lateLife) (censusTarget (population n lateLife) (lateLife true))
      (lateLife true) headsEv = 3⁻¹
```

```lean
/-- The evidence for the shared-history target and for the room-`A` target, before the label
(`h = [validate]`) and after it (`h = lateLife true`). Before the label the shared target has
`4/3` of the room-`A` target's evidence, after it `2/3`: **observing the label moves the bridge
weights**, by a factor of 2. -/
theorem lateBeauty_evidence :
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith [Signal.validate])) [Signal.validate] = 1 ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith [Signal.validate])) (lateLife true) = 2⁻¹ ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith (lateLife true))) [Signal.validate] = 3 / 4 ∧
    evidence prior (population n lateLife) (select (population n lateLife)
        (startsWith (lateLife true))) (lateLife true) = 3 / 4
```

```lean
/-- The three late-label targets: shared history (weight `w₀`), room `A`, room `B`. -/
noncomputable def lateTargets (w₀ wA wB : ℝ≥0∞) : Bridge World (Agent n) :=
  censusMix ![w₀, wA, wB] ![select (population n lateLife) (startsWith [Signal.validate]),
    select (population n lateLife) (startsWith (lateLife true)),
    select (population n lateLife) (startsWith (lateLife false))]
```

```lean
/-- **Late-label Beauty under a mixture of targets**, after seeing room `A`. -/
theorem lateBeauty_mix (w₀ wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ wA wB) (lateLife true) headsEv =
      (w₀ + wA) / (2 * w₀ + 3 * wA)
```

```lean
/-- Before the label (`h = [validate]`). -/
theorem lateBeauty_mix_pre (w₀ wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ wA wB) [Signal.validate] headsEv =
      (2 * w₀ + wA + wB) / (4 * w₀ + 3 * wA + 3 * wB)
```

```lean
/-- **Conservation of expected evidence holds**: with symmetric room weights the answer before
the label equals the answer after it, although the bridge weights moved
(`lateBeauty_evidence`). -/
theorem lateBeauty_pre_eq_post (w₀ w₁ : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w₀ w₁ w₁) [Signal.validate] headsEv =
      post prior (population n lateLife) (lateTargets n w₀ w₁ w₁) (lateLife true) headsEv
```

```lean
theorem inv_div_inv_add (x y : ℝ≥0∞) (hx0 : x ≠ 0) (hxt : x ≠ ⊤) (hy0 : y ≠ 0)
    (hyt : y ≠ ⊤) : x⁻¹ / (x⁻¹ + (y⁻¹ + y⁻¹)) = y / (y + (x + x))
```

```lean
/-- `(n+1)⁻¹ / ((n+1)⁻¹ + 2 (n+2)⁻¹) = (n+2)/(3n+4)`, the SSA answer among `n` bystanders. -/
theorem null_formula (n : ℕ) :
    (1 + (n : ℝ≥0∞))⁻¹ / ((1 + (n : ℝ≥0∞))⁻¹ + ((2 + (n : ℝ≥0∞))⁻¹ + (2 + (n : ℝ≥0∞))⁻¹)) =
      ((n : ℝ≥0∞) + 2) / (3 * n + 4)
```

```lean
/-- Sailor's child (or early-label Beauty), target = the null history before the divergence,
shared with the `n` bystanders: SSA over everybody. -/
theorem early_null :
    post prior (population n earlyLife) (censusTarget (population n earlyLife) [])
      (earlyLife true) headsEv = ((n : ℝ≥0∞) + 2) / (3 * n + 4)
```

```lean
/-- Target = the history after the divergence: **thirder**. -/
theorem early_full :
    post prior (population n earlyLife) (censusTarget (population n earlyLife) [Signal.room true])
      (earlyLife true) headsEv = 3⁻¹
```

```lean
/-- §1.8 condition 4: the orbit target `{h_A, f h_A}` (`f` swaps the label): **halfer**. -/
theorem early_orbit :
    post prior (population n earlyLife)
      (orbitTarget (population n earlyLife) (earlyLife true) (earlyLife false))
      (earlyLife true) headsEv = 2⁻¹
```

```lean
/-- The single target `h_A` (weight `a`) and the orbit `{h_A, f h_A}` (weight `b`). -/
theorem early_orbit_mix (a b : ℝ≥0∞) :
    post prior (population n earlyLife)
      (censusMix ![a, b] ![select (population n earlyLife) (startsWith (earlyLife true)),
        select (population n earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv = (a + b) / (3 * a + 2 * b)
```

```lean
/-- **If the pair test costs at least as much as the single test, the answer is at most
`2/5`.** This is a conditional: a predicate bridge is priced by its test, and the pair test
"any label, then the shared rest" is not in general dearer than "label `A`, then the shared
rest", so `b ≤ a` is an assumption, not a consequence of describing `g` and `f`. With equal
prices the answer is the same as for late-label Beauty (`late_eq_early`). With `b = 0` it is
`1/3`. -/
theorem early_orbit_mix_le (a b : ℝ≥0∞) (hb : b ≤ a) (ha : a ≠ ⊤) :
    post prior (population n earlyLife)
      (censusMix ![a, b] ![select (population n earlyLife) (startsWith (earlyLife true)),
        select (population n earlyLife)
          fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s])
      (earlyLife true) headsEv ≤ 2 / 5
```

```lean
/-- Likelihoods (H2): for `h_A` the single target has evidence `3/4`, the orbit `1/2`. So
posterior odds orbit : single are `(2/3)·(b/a)`. -/
theorem early_evidence :
    evidence prior (population n earlyLife)
      (select (population n earlyLife) (startsWith (earlyLife true))) (earlyLife true) = 3 / 4 ∧
    evidence prior (population n earlyLife)
      (select (population n earlyLife)
        fun s => startsWith (earlyLife true) s || startsWith (earlyLife false) s)
      (earlyLife true) = 2⁻¹
```

```lean
/-- The halting version of the single target is SIA: thirder. -/
theorem early_halt :
    post prior (population n earlyLife) (predHalt (population n earlyLife)
      (startsWith [Signal.room true])) (earlyLife true) headsEv = 3⁻¹
```

```lean
/-- The label-blind pair test for early-label Beauty: "after the first symbol, the stream is
the shared validation content". It matches both copies and no bystander. -/
def restIsShared (s : List Signal) : Bool := decide (s.tail = [Signal.validate])
```

```lean
/-- The three early-label tests, priced by their own descriptions: the pair test (weight `wP`)
and the two full histories. -/
noncomputable def earlyTargets (wP wA wB : ℝ≥0∞) : Bridge World (Agent n) :=
  censusMix ![wP, wA, wB] ![select (population n earlyLife) restIsShared,
    select (population n earlyLife) (startsWith (earlyLife true)),
    select (population n earlyLife) (startsWith (earlyLife false))]
```

```lean
/-- Early-label Beauty under the three tests. -/
theorem earlyBeauty_mix (wP wA wB : ℝ≥0∞) :
    post prior (population n earlyLife) (earlyTargets n wP wA wB) (earlyLife true) headsEv =
      (wP + wA) / (2 * wP + 3 * wA)
```

```lean
/-- **Order invariance for predicate bridges.** Price each bridge by its test. Late-label
Beauty has the tests {shared pre-label prefix, full `A` history, full `B` history}; early-label
Beauty has {label-blind "the rest is the shared content", full `A`, full `B`}. Both have one
test matching the two copies and two matching one copy each, so with equal weights
(`w_shared = w_pair`) the two posteriors on heads agree: the order in which the label arrives
is irrelevant. -/
theorem late_eq_early (n : ℕ) (w wA wB : ℝ≥0∞) :
    post prior (population n lateLife) (lateTargets n w wA wB) (lateLife true) headsEv =
      post prior (population n earlyLife) (earlyTargets n w wA wB) (earlyLife true) headsEv
```

```lean
/-- The predicate "I have been told my father is sailor #ID". -/
def toldPred (s : List Signal) : Bool := decide (Signal.told ∈ s)
```

```lean
/-- (H3) The told Sailor's children, predicate census on "told": **halfer**, although their
lives diverge from birth. -/
theorem told_shared :
    post prior (population n toldLife) (predCensus (population n toldLife) toldPred)
      (toldLife true) headsEv = 2⁻¹
```

```lean
/-- The told child, target = own childhood `[room A]`: **thirder**. -/
theorem told_single :
    post prior (population n toldLife) (censusTarget (population n toldLife) [Signal.room true])
      (toldLife true) headsEv = 3⁻¹
```

```lean
/-- (H3) Mixture of the single target (weight `a`) and the "told" predicate (weight `c`):
`(a + c)/(3a + 2c)`. With `K(told) ≤ K(single) + O(1)` the halfer part is not suppressed. -/
theorem told_mix (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith [Signal.room true]),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c)
```

```lean
/-- The four-world Beauty population without bystanders, ordered rooms. -/
def beauty0 : Population World Bool Signal :=
  ⟨fun w r => aliveIn 0 w (.inl r), fun _ r => lateLife r⟩
```


## `SOA/InfoCriterion.lean`

```lean
structure on `Coin` and `Side` -/
```

```lean
theorem Coin.sum_eq {M : Type*} [AddCommMonoid M] (f : Coin → M) : ∑ c, f c = f .H + f .T
```

```lean
theorem Side.sum_eq {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ x, f x = f .A + f .B
```

```lean
theorem indepFun_iff_singleton {Ω β γ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → β) (g : Ω → γ) :
    IndepFun f g μ ↔ ∀ a c, μ (f ⁻¹' {a} ∩ g ⁻¹' {c}) = μ (f ⁻¹' {a}) * μ (g ⁻¹' {c})
```

```lean
/-- `Z⁻¹a = Z⁻¹b · Z⁻¹d ↔ aZ = bd` for `Z ≠ 0, ∞`. -/
theorem inv_mul_eq_iff {Z a b d : ℝ≥0∞} (h0 : Z ≠ 0) (ht : Z ≠ ∞) :
    Z⁻¹ * a = Z⁻¹ * b * (Z⁻¹ * d) ↔ a * Z = b * d
```

```lean
/-- Rank-one criterion: a real table `m g y` with nonzero total is
the product of its margins (divided by the total) iff all its 2×2 minors vanish. -/
theorem margins_iff_cross {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℝ)
    (hZ : ∑ g, ∑ y, m g y ≠ 0) :
    (∀ g y, m g y * (∑ g', ∑ y', m g' y') = (∑ y', m g y') * ∑ g', m g' y) ↔
      ∀ g g' y y', m g y * m g' y' = m g y' * m g' y
```

```lean
/-- Outcomes: `(C, G, (X, S))`. -/
abbrev Outcome (Hist : Type) := Coin × Side × (Side × Hist)
```

```lean
/-- The coin `C`. -/
def coinV (ω : Outcome Hist) : Coin := ω.1
```

```lean
/-- The auxiliary world variable `G` (heads room / first port). -/
def auxV (ω : Outcome Hist) : Side := ω.2.1
```

```lean
/-- The location `X` of the observer whose stream is output. -/
def locV (ω : Outcome Hist) : Side := ω.2.2.1
```

```lean
/-- The output stream `S`. -/
def streamV (ω : Outcome Hist) : Hist := ω.2.2.2
```

```lean
/-- What the agent is: her location and her stream. -/
def agentV (ω : Outcome Hist) : Side × Hist := ω.2.2
```

```lean
/-- `P_L`-weight of: world `(c, g)` (prior `1/4`), the bridge outputs the stream of the
observer at `x` (who must exist), and that stream is `s`. -/
def mass (b : Bridge) (K : Side → Hist → ℚ) (ω : Outcome Hist) : ℚ :=
  1 / 4 * (if occupied ⟨ω.1, ω.2.1⟩ ω.2.2.1 then b.sel ⟨ω.1, ω.2.1⟩ ω.2.2.1 else 0) *
    K ω.2.2.1 ω.2.2.2
```

```lean
/-- The model of `SOA.lean` is the `(C, G)`-marginal of `mass`: `weight` sums `mass` over the
location. -/
theorem weight_eq_sum_mass (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (c : Coin) (g : Side) :
    weight b K h ⟨c, g⟩ = ∑ x, mass b K (c, g, (x, h))
```

```lean
/-- The joint law as a finite measure on outcomes. -/
noncomputable def law (b : Bridge) (K : Side → Hist → ℚ) : Measure (Outcome Hist) :=
  ∑ ω, ENNReal.ofReal (mass b K ω) • Measure.dirac ω
```

```lean
theorem law_apply (b : Bridge) (K : Side → Hist → ℚ) (s : Set (Outcome Hist)) :
    law b K s = ∑ ω, s.indicator (fun ω => ENNReal.ofReal (mass b K ω)) ω
```

```lean
/-- **`G` carries no information about the agent given `C = c`**: `G ⊥ (X, S) | C = c`. -/
def GIrrelevant (b : Bridge) (K : Side → Hist → ℚ) (c : Coin) : Prop :=
  IndepFun auxV agentV ((law b K)[|coinV ⁻¹' {c}])
```

```lean
theorem mass_nonneg {b : Bridge} {K : Side → Hist → ℚ} (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (ω : Outcome Hist) : 0 ≤ mass b K ω
```

```lean
/-- The weight of `(c, g, y)` as a real number. -/
def massR (b : Bridge) (K : Side → Hist → ℚ) (c : Coin) (g : Side) (y : Side × Hist) : ℝ :=
  mass b K (c, g, y)
```

```lean
theorem massR_nonneg {b : Bridge} {K : Side → Hist → ℚ} (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (g : Side) (y : Side × Hist) : 0 ≤ massR b K c g y
```

```lean
/-- The law of `{C = c, P(G, (X, S))}`. -/
theorem law_coin_and (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (P : Side → Side × Hist → Prop) [∀ g y, Decidable (P g y)] :
    law b K {ω | ω.1 = c ∧ P ω.2.1 ω.2.2} =
      ENNReal.ofReal (∑ g, ∑ y, if P g y then massR b K c g y else 0)
```

```lean
/-- **`G ⊥ (X, S) | C = c` is the vanishing of the 2×2 minors of the weights.** -/
theorem gIrrelevant_iff (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (c : Coin) (hpos : ∑ g, ∑ y, mass b K (c, g, y) ≠ 0) :
    GIrrelevant b K c ↔ ∀ g g' y y',
      mass b K (c, g, y) * mass b K (c, g', y') = mass b K (c, g, y') * mass b K (c, g', y)
```

```lean
theorem mass_tails (b : Bridge) (K : Side → Hist → ℚ) (g x : Side) (s : Hist) :
    mass b K (.T, g, (x, s)) = 1 / 4 * b.sel ⟨.T, g⟩ x * K x s
```

```lean
theorem mass_heads (b : Bridge) (K : Side → Hist → ℚ) (g x : Side) (s : Hist) :
    mass b K (.H, g, (x, s)) = if g = x then 1 / 4 * b.sel ⟨.H, g⟩ x * K x s else 0
```

```lean
/-- A bridge is *blind to `G` on tails* if its tails selection does not read the auxiliary
variable. The tails world itself does not depend on `G`, so every bridge that only looks at
the world's occupants is blind; `slot` and `census` are. -/
def TailsBlind (b : Bridge) : Prop := ∀ x, b.sel ⟨.T, .A⟩ x = b.sel ⟨.T, .B⟩ x
```

```lean
theorem slot_tailsBlind : TailsBlind slot := fun _ => rfl
```

```lean
theorem census_tailsBlind : TailsBlind census := fun _ => rfl
```

```lean
/-- Under a `G`-blind bridge, `G ⊥ (X, S) | C = T`, for every life kernel. -/
theorem gIrrelevant_tails_of_tailsBlind (b : Bridge) (K : Side → Hist → ℚ)
    (hb : ∀ w x, 0 ≤ b.sel w x) (hK : ∀ x s, 0 ≤ K x s)
    (hpos : ∑ g, ∑ y, mass b K (.T, g, y) ≠ 0) (hblind : TailsBlind b) :
    GIrrelevant b K .T
```

```lean
/-- Total tails weight under `slot` or `census`: both select each tails occupant with `1/2`. -/
theorem sum_mass_tails_half (b : Bridge) (hb : ∀ g x, b.sel ⟨.T, g⟩ x = 1 / 2)
    (K : Side → Hist → ℚ) :
    ∑ g, ∑ y, mass b K (.T, g, y) = 1 / 4 * ∑ x, ∑ s, K x s
```

```lean
/-- **Reading 1 holds for the thirder bridge.** -/
theorem slot_gIrrelevant_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hK0 : ∑ x, ∑ s, K x s ≠ 0) : GIrrelevant slot K .T
```

```lean
/-- **Reading 1 holds for the halfer bridge too.** -/
theorem census_gIrrelevant_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hK0 : ∑ x, ∑ s, K x s ≠ 0) : GIrrelevant census K .T
```

```lean
/-- On heads `G` is who exists, so it is relevant to the agent under any bridge that outputs
both possible heads occupants, as soon as the two occupants' lives have some support. -/
theorem not_gIrrelevant_heads (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (hpos : ∑ g, ∑ y, mass b K (.H, g, y) ≠ 0)
    (hA : b.sel ⟨.H, .A⟩ .A ≠ 0) (hB : b.sel ⟨.H, .B⟩ .B ≠ 0) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) : ¬ GIrrelevant b K .H
```

```lean
/-- The bridge that *reads* `G` on tails: it outputs the observer in room `G` in every world.
This is the §1.6.1 reading "given `T`, `A` vs `B` is the uncertainty about which of the two
agents they are": it identifies the location `X` with the auxiliary variable `G`. -/
def tracking : Bridge := ⟨fun w x => if x = w.aux then 1 else 0⟩
```

```lean
theorem tracking_symmetric : tracking.Symmetric
```

```lean
theorem tracking_post : labelPost tracking = 1 / 2
```

```lean
/-- **Reading 1 is not bridge-independent.** Under `tracking`, `G` is relevant given tails.
So "the tails world does not depend on `G`" does not make `G` irrelevant to the agent under
every bridge; it does under every `G`-blind bridge. -/
theorem tracking_not_gIrrelevant_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hpos : ∑ g, ∑ y, mass tracking K (.T, g, y) ≠ 0) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) : ¬ GIrrelevant tracking K .T
```

```lean
/-- `slot` spends half its heads weight on the empty room; given the coin, its law is the
census law. -/
theorem mass_slot (K : Side → Hist → ℚ) (ω : Outcome Hist) :
    mass slot K ω = (match ω.1 with | .H => 1 / 2 | .T => 1) * mass census K ω
```

```lean
/-- **The conditional law of `(G, X, S)` given the coin is the same under `slot` and `census`**,
for every life kernel and every coin value. -/
theorem cond_law_slot_eq_census (K : Side → Hist → ℚ) (c : Coin) :
    (law slot K)[|coinV ⁻¹' {c}] = (law census K)[|coinV ⁻¹' {c}]
```

```lean
/-- Hence reading 1 (or any other property of the law given the coin) gives the same verdict for
the two bridges, for every coin value and kernel. -/
theorem gIrrelevant_slot_iff_census (K : Side → Hist → ℚ) (c : Coin) :
    GIrrelevant slot K c ↔ GIrrelevant census K c
```

```lean
/-- **The criterion does not determine the answer.** Both bridges satisfy reading 1 (`G`
irrelevant given tails, relevant given heads), and they answer `1/3` and `1/2`. -/
theorem criterion_does_not_determine_answer (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    {s s' : Hist} (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) (hK0 : ∑ x, ∑ s, K x s ≠ 0) :
    (GIrrelevant slot K .T ∧ ¬ GIrrelevant slot K .H) ∧
      (GIrrelevant census K .T ∧ ¬ GIrrelevant census K .H) ∧
      labelPost slot = 1 / 3 ∧ labelPost census = 1 / 2
```

```lean
/-- Given tails and the agent's stream `s`, both locations keep positive weight: the stream does
not tell the agent which room she is in. -/
def LocUncertain (b : Bridge) (K : Side → Hist → ℚ) (s : Hist) : Prop :=
  ∀ x, law b K {ω | ω.1 = .T ∧ ω.2.2 = (x, s)} ≠ 0
```

```lean
theorem law_tails_loc (b : Bridge) (K : Side → Hist → ℚ) (hb : ∀ w x, 0 ≤ b.sel w x)
    (hK : ∀ x s, 0 ≤ K x s) (x : Side) (s : Hist) :
    law b K {ω | ω.1 = .T ∧ ω.2.2 = (x, s)} =
      ENNReal.ofReal (∑ g, (mass b K (.T, g, (x, s)) : ℝ))
```

```lean
/-- Before the room label (`K A s = K B s > 0`), under `slot` or `census`, the location is
uncertain given tails. -/
theorem locUncertain_of_shared (b : Bridge) (hb : ∀ g x, b.sel ⟨.T, g⟩ x = 1 / 2)
    (hb0 : ∀ w x, 0 ≤ b.sel w x) (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) (s : Hist)
    (hs : ∀ x, K x s ≠ 0) : LocUncertain b K s
```

```lean
/-- With an `A`-only stream (§1.8 from the start; the Sailor's Child), the stream fixes the
location under *every* bridge. -/
theorem not_locUncertain_of_exclusive (b : Bridge) (hb : ∀ w x, 0 ≤ b.sel w x)
    (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) (s : Hist) (hB : K .B s = 0) :
    ¬ LocUncertain b K s
```

```lean
/-- **Reading 2 puts §1.8 with the Sailor's Child, and under any one bridge they get the same
answer.** For any bridge, any `A`-only history of Beauty told her room before validation
(`K₁`, §1.8) and any `A`-only history of the Amsterdam child (`K₂`): neither stream leaves the
location uncertain, and the posteriors on heads coincide (`SOA.history_irrelevant`). Stuart's
§1.8 halfer verdict and §1.7.1 thirder verdict therefore cannot both follow from one bridge;
reading 2 sides with neither by itself. -/
theorem early_label_eq_sailor (b : Bridge) (hb : ∀ w x, 0 ≤ b.sel w x)
    {H₁ H₂ : Type} [Fintype H₁] [MeasurableSpace H₁] [MeasurableSingletonClass H₁]
    [Fintype H₂] [MeasurableSpace H₂] [MeasurableSingletonClass H₂]
    (K₁ : Side → H₁ → ℚ) (K₂ : Side → H₂ → ℚ) (hK₁ : ∀ x s, 0 ≤ K₁ x s)
    (hK₂ : ∀ x s, 0 ≤ K₂ x s) (h₁ : H₁) (h₂ : H₂) (hB₁ : K₁ .B h₁ = 0) (hA₁ : K₁ .A h₁ ≠ 0)
    (hB₂ : K₂ .B h₂ = 0) (hA₂ : K₂ .A h₂ ≠ 0) :
    ¬ LocUncertain b K₁ h₁ ∧ ¬ LocUncertain b K₂ h₂ ∧ post b K₁ h₁ = post b K₂ h₂
```

```lean
/-- `P_L(C = c ∧ the bridge outputs an experimental stream)`. -/
def existMass (b : Bridge) (c : Coin) : ℚ :=
  ∑ g, ∑ x, 1 / 4 * (if occupied ⟨c, g⟩ x then b.sel ⟨c, g⟩ x else 0)
```

```lean
theorem existMass_heads (b : Bridge) (hs : b.Symmetric) : existMass b .H = 1 / 2 * sHA b
```

```lean
theorem existMass_tails (b : Bridge) (hs : b.Symmetric) :
    existMass b .T = 1 / 2 * (sTA b + sTB b)
```

```lean
/-- For a symmetric bridge the answer is `P(C = H | the bridge outputs a stream)`. -/
theorem labelPost_eq_existence (b : Bridge) (hs : b.Symmetric) :
    labelPost b = existMass b .H / (existMass b .H + existMass b .T)
```

```lean
/-- **The halfer bridges are exactly those for which existence says nothing about the coin.** -/
theorem halfer_iff_existence_uninformative (b : Bridge) (hs : b.Symmetric)
    (hpos : 0 < existMass b .H + existMass b .T) :
    labelPost b = 1 / 2 ↔ existMass b .H = existMass b .T
```

```lean
theorem census_existence_uninformative : existMass census .H = existMass census .T
```

```lean
theorem slot_existence_informative : existMass slot .T = 2 * existMass slot .H
```

```lean
/-- Beauty before the plaque: both observers' streams are the same fair bit. -/
def sharedLife : Side → Bool → ℚ := fun _ _ => 1 / 2
```

```lean
/-- Divergent lives (Sailor's Child, or §1.8): `A` sees `true`, `B` sees `false`. -/
def divergentLife : Side → Bool → ℚ := fun x s => if (x = .A) = (s = true) then 1 else 0
```

```lean
theorem sum_sharedLife : ∑ x, ∑ s, sharedLife x s = 2
```

```lean
theorem sum_divergentLife : ∑ x, ∑ s, divergentLife x s = 2
```


## `SOA/Multiverse.lean`

```lean
class has the same size;
  `globalCensus_ne_example` shows that it differs otherwise (§3.1.2).
* `copiedCensus_eq`, `joint_copied_census`: a census over all copies of a copied-parallel world
  is the copy-address bridge applied to the per-world census, so it agrees with the single
  universe for every reference class.
-/
```

```lean
/-- The region-address bridge: to output observer `o` of region `v` of the multiverse, name
`v` with a code of weight `μ {v}`, then run the single-universe bridge `b` in that region. -/
noncomputable def multiverseBridge (μ : Measure V) (b : Bridge V O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => μ {vo.1} * b.sel vo.1 vo.2⟩
```

```lean
/-- The multiverse life kernel for the history `h` followed by the observation "my region is
in `S`": the observer `(v, o)` has `o`'s life if `v ∈ S`. -/
noncomputable def regionKernel (K : O → H → ℝ≥0∞) (S : Set V) : V × O → H → ℝ≥0∞ :=
  fun vo h => S.indicator (fun _ => K vo.2 h) vo.1
```

```lean
theorem lintegral_restrict_fintype (μ : Measure V) (S : Set V) (g : V → ℝ≥0∞) :
    ∫⁻ v in S, g v ∂μ = ∑ v, S.indicator g v * μ {v}
```

```lean
theorem joint_dirac_unit (b : Bridge Unit (V × O)) (K' : V × O → H → ℝ≥0∞) (h : H) :
    joint (Measure.dirac ()) b K' h Set.univ = ∑ v, ∑ o, b.sel () (v, o) * K' (v, o) h
```

```lean
/-- **Footnote 4xo6p3x6kky.** The multiverse with the region-address bridge gives every history
and every region event exactly the single-universe weight. -/
theorem joint_multiverse (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K S) h Set.univ =
      joint μ b K h S
```

```lean
/-- Hence the posterior on regions is the single-universe posterior on worlds. -/
theorem post_multiverse (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K S) h Set.univ /
        joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K Set.univ) h Set.univ =
      post μ b K h S
```

```lean
/-- A bridge that names observers of the multiverse without paying for the region address. -/
def freeMultiverseBridge (b : Bridge V O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => b.sel vo.1 vo.2⟩
```

```lean
/-- The uniform law on `Ω = |V|` equiprobable initial conditions. -/
noncomputable def uniform (V : Type*) [Fintype V] [MeasurableSpace V] : Measure V :=
  (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
```

```lean
theorem uniform_singleton [Nonempty V] (v : V) : uniform V {v} = (Fintype.card V : ℝ≥0∞)⁻¹
```

```lean
/-- **SIA's factor `Ω`.** Without paying for the address, the multiverse gets `Ω` times the
single-universe weight. -/
theorem joint_multiverse_free [Nonempty V] (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (freeMultiverseBridge b) (regionKernel K S) h Set.univ =
      Fintype.card V * joint (uniform V) b K h S
```

```lean
/-- The copy-address bridge: name one of the `n` copies (weight `1/n`), then run `b`. -/
noncomputable def copiedBridge (n : ℕ) (b : Bridge V O) : Bridge V (Fin n × O) :=
  ⟨fun v io => (n : ℝ≥0∞)⁻¹ * b.sel v io.2⟩
```

```lean
/-- Every copy of `o` lives `o`'s life. -/
def copyKernel (n : ℕ) (K : O → H → ℝ≥0∞) : Fin n × O → H → ℝ≥0∞ := fun io h => K io.2 h
```

```lean
/-- The copied-parallel model with the copy-address bridge is the single universe, for every
event. -/
theorem joint_copied (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (b : Bridge V O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set V) :
    joint μ (copiedBridge n b) (copyKernel n K) h E = joint μ b K h E
```

```lean
/-- Copies named for free. -/
def freeCopiedBridge (n : ℕ) (b : Bridge V O) : Bridge V (Fin n × O) :=
  ⟨fun v io => b.sel v io.2⟩
```

```lean
/-- **SIA's factor for copies.** -/
theorem joint_copied_free (μ : Measure V) (n : ℕ) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set V) :
    joint μ (freeCopiedBridge n b) (copyKernel n K) h E = n * joint μ b K h E
```

```lean
/-- Census over the whole multiverse: list every reference-class member of every region and
pick one uniformly. -/
noncomputable def globalCensus (R : V → Finset O) : Bridge Unit (V × O) :=
  ⟨fun _ vo => if vo.2 ∈ R vo.1 then ((∑ v, (R v).card : ℕ) : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
theorem sum_card_of_card_eq (R : V → Finset O) {r : ℕ} (hR : ∀ v, (R v).card = r) :
    (∑ v, (R v).card : ℕ) = Fintype.card V * r
```

```lean
/-- **§3.1.2, constant reference classes.** If every region's reference class has the same
number `r` of members, the global census of the multiverse is the single-universe census
(SSA) with uniform prior. -/
theorem joint_globalCensus_of_card_eq [Nonempty V] (R : V → Finset O) {r : ℕ}
    (hR : ∀ v, (R v).card = r) (K : O → H → ℝ≥0∞) (h : H) (S : Set V) :
    joint (Measure.dirac ()) (globalCensus R) (regionKernel K S) h Set.univ =
      joint (uniform V) (censusBridge R) K h S
```

```lean
/-- **§3.1.2, varying reference classes: the global census differs.** Two regions; observer
`false` is in both reference classes, observer `true` only in region `true`'s. For the history
that only `false` can have, the per-universe census gives weight `3/4`, the global census
`2/3`. -/
theorem globalCensus_ne_example :
    let R : Bool → Finset Bool := fun v => if v then {false, true} else {false}
    let K : Bool → Unit → ℝ≥0∞ := fun o _ => if o then 0 else 1
    joint (Measure.dirac ()) (globalCensus R) (regionKernel K Set.univ) () Set.univ ≠
      joint (uniform Bool) (censusBridge R) K () Set.univ
```

```lean
/-- A census over all `n` copies of a copied-parallel world (reference class `Fin n × R v`). -/
noncomputable def copiedCensus (n : ℕ) (R : V → Finset O) : Bridge V (Fin n × O) :=
  censusBridge fun v => (Finset.univ : Finset (Fin n)) ×ˢ R v
```

```lean
/-- A census over all copies *is* the copy-address bridge applied to the per-world census. -/
theorem copiedCensus_eq (n : ℕ) (R : V → Finset O) :
    copiedCensus n R = copiedBridge n (censusBridge R)
```

```lean
/-- So the copied-parallel census agrees with the single universe for every reference class:
copying multiplies every reference class by `n` and divides by `n` again. -/
theorem joint_copied_census (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (R : V → Finset O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set V) :
    joint μ (copiedCensus n R) (copyKernel n K) h E = joint μ (censusBridge R) K h E
```


## `SOA/Forgetful.lean`

```lean
/-- The three awakenings of forgetful Sleeping Beauty. -/
inductive Awakening
  /-- Heads, Monday. -/
  | hMon
  /-- Tails, Monday. -/
  | tMon
  /-- Tails, Tuesday. -/
  | tTue
  deriving DecidableEq
```

```lean
/-- The coin outcome of each awakening. -/
def Awakening.coin : Awakening → Coin
  | .hMon => .H
  | .tMon => .T
  | .tTue => .T
```

```lean
/-- The two readings of Wednesday for the `(T, Mon)` stream. -/
inductive Reading
  /-- The `(T, Mon)` stream ends after Monday (§2.3). -/
  | death
  /-- The `(T, Mon)` stream merges with the `(T, Tue)` stream into one Wednesday. -/
  | merger
  deriving DecidableEq
```

```lean
/-- The observation stream of awakening `a` whose awakening experience is `e` and whose
Wednesday experience is `f`. Under stream death the `(T, Mon)` stream stops at `[e]`. -/
def stream : Reading → Awakening → α → α → List α
  | .death, .tMon, e, _ => [e]
  | _, _, e, f => [e, f]
```

```lean
/-- SOA's stream semimeasure restricted to awakenings in `S`: the weight of streams that begin
with `h`. Each awakening `a` has weight `w a`; its awakening experience has law `Kw` and its
Wednesday experience law `Kd`. -/
def rhoOn (S : Awakening → Prop) [DecidablePred S] (r : Reading) (w : Awakening → ℚ)
    (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  ∑ a, ∑ e, ∑ f, if S a ∧ h <+: stream r a e f then w a * Kw e * Kd f else 0
```

```lean
/-- `ρ(h)`: total weight of streams beginning with `h`. -/
def rho (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  rhoOn (fun _ => True) r w Kw Kd h
```

```lean
/-- `P(H | h) = ρ(h, coin = H) / ρ(h)`. -/
def post (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  rhoOn (fun a => a.coin = .H) r w Kw Kd h / rho r w Kw Kd h
```

```lean
theorem Awakening.univ_eq : (Finset.univ : Finset Awakening) = {.hMon, .tMon, .tTue} := rfl
```

```lean
theorem Awakening.sum_eq {M : Type} [AddCommMonoid M] (g : Awakening → M) :
    ∑ a, g a = g .hMon + g .tMon + g .tTue
```

```lean
theorem sum_wednesday (r : Reading) (a : Awakening) (w : Awakening → ℚ) (Kw Kd : α → ℚ)
    (e f : α) :
    (∑ e', ∑ f', if [e, f] <+: stream r a e' f' then w a * Kw e' * Kd f' else 0) =
      if r = .death ∧ a = .tMon then 0 else w a * Kw e * Kd f
```

```lean
theorem sum_awake (r : Reading) (a : Awakening) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α) :
    (∑ e', ∑ f', if [e] <+: stream r a e' f' then w a * Kw e' * Kd f' else 0) =
      w a * Kw e * ∑ f, Kd f
```

```lean
theorem rhoOn_wednesday (S : Awakening → Prop) [DecidablePred S] (r : Reading)
    (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α) :
    rhoOn S r w Kw Kd [e, f] =
      (∑ a, if S a ∧ ¬ (r = .death ∧ a = .tMon) then w a else 0) * (Kw e * Kd f)
```

```lean
theorem rhoOn_awake (S : Awakening → Prop) [DecidablePred S] (r : Reading) (w : Awakening → ℚ)
    (Kw Kd : α → ℚ) (e : α) :
    rhoOn S r w Kw Kd [e] = (∑ a, if S a then w a else 0) * (Kw e * ∑ f, Kd f)
```

```lean
theorem post_wednesday_death (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α)
    (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death w Kw Kd [e, f] = w .hMon / (w .hMon + w .tTue)
```

```lean
theorem post_wednesday_merger (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α)
    (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger w Kw Kd [e, f] = w .hMon / (w .hMon + w .tMon + w .tTue)
```

```lean
/-- During the experiment both readings agree: the awakening history `[e]` does not yet see
whether the `(T, Mon)` stream continues. -/
theorem post_awake (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (he : Kw e ≠ 0) (hKd : ∑ f, Kd f = 1) :
    post r w Kw Kd [e] = w .hMon / (w .hMon + w .tMon + w .tTue)
```

```lean
theorem wednesday_mass_death (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (hKd : ∑ f, Kd f = 1) :
    ∑ f, rho .death w Kw Kd [e, f] = rho .death w Kw Kd [e] - w .tMon * Kw e
```

```lean
theorem wednesday_mass_merger (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (hKd : ∑ f, Kd f = 1) :
    ∑ f, rho .merger w Kw Kd [e, f] = rho .merger w Kw Kd [e]
```

```lean
/-- SOA's in-experiment weights from the post: `1/2` on `(H, Mon)`, `1/4` on each tails
awakening. They are the coin prior `1/2` times the census bridge `SOA.census` (weight `1` for
the only heads awakening, `1/2` for each tails awakening). -/
def censusWeights : Awakening → ℚ
  | .hMon => 1 / 2 * SOA.census.sel ⟨.H, .A⟩ .A
  | .tMon => 1 / 2 * SOA.census.sel ⟨.T, .A⟩ .A
  | .tTue => 1 / 2 * SOA.census.sel ⟨.T, .A⟩ .B
```

```lean
/-- The slot bridge `SOA.slot` (name a day, halt if she is asleep then) gives `1/4` to each
awakening. -/
def slotWeights : Awakening → ℚ
  | .hMon => 1 / 2 * SOA.slot.sel ⟨.H, .A⟩ .A
  | .tMon => 1 / 2 * SOA.slot.sel ⟨.T, .A⟩ .A
  | .tTue => 1 / 2 * SOA.slot.sel ⟨.T, .A⟩ .B
```

```lean
theorem censusWeights_eq : censusWeights = fun a => match a with
    | .hMon => (1 / 2 : ℚ) | .tMon => 1 / 4 | .tTue => 1 / 4
```

```lean
/-- **The post's "two-thirder".** -/
theorem census_wednesday_death (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death censusWeights Kw Kd [e, f] = 2 / 3
```

```lean
/-- **The merger reading of footnote 5r2d68xam4e: back to `1/2`.** -/
theorem census_wednesday_merger (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger censusWeights Kw Kd [e, f] = 1 / 2
```

```lean
/-- In the experiment SOA is a halfer, under either reading. -/
theorem census_awake (r : Reading) (Kw Kd : α → ℚ) (e : α) (he : Kw e ≠ 0)
    (hKd : ∑ f, Kd f = 1) :
    post r censusWeights Kw Kd [e] = 1 / 2
```

```lean
theorem slot_wednesday_death (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death slotWeights Kw Kd [e, f] = 1 / 2
```

```lean
theorem slot_wednesday_merger (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger slotWeights Kw Kd [e, f] = 1 / 3
```


## `SOA/Solomonoff/Basic.lean`

```lean
theorem in `SOA.Solomonoff` means.
```

```lean
/-- Infinite input tapes. -/
abbrev Tape := ℕ → Bool
```

```lean
/-- A fair coin: the Bernoulli measure on `Bool` giving mass `1/2` to `true` (and so `1/2` to
`false`). `SOA.Solomonoff.coin_singleton` in `Measure.lean` proves `coin {b} = 2⁻¹`. -/
noncomputable def coin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩
```

```lean
/-- Fair-coin measure on tapes. -/
noncomputable def tapeMeasure : Measure Tape := Measure.infinitePi (fun _ : ℕ => coin)
```

```lean
/-- The first `n` bits of a tape. -/
def Tape.take (ω : Tape) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i
```

```lean
/-- The tape that reads `c` first and then `ω`. -/
def Tape.prepend (c : List Bool) (ω : Tape) : Tape :=
  fun i => if h : i < c.length then c.get ⟨i, h⟩ else ω (i - c.length)
```

```lean
/-- A monotone machine with output alphabet `α`. -/
structure MonoMachine (α : Type) [Primcodable α] where
  run : List Bool → List α
  mono : ∀ p q : List Bool, p <+: q → run p <+: run q
  comp : Computable run
```

```lean
/-- The tapes on which `U` eventually outputs something beginning with `h`. -/
def Produces (U : MonoMachine α) (h : List α) : Set Tape :=
  {ω | ∃ n, h <+: U.run (ω.take n)}
```

```lean
/-- Solomonoff's semimeasure for `U`: `M U h = P(U's output begins with h)`. -/
noncomputable def M (U : MonoMachine α) (h : List α) : ℝ≥0∞ :=
  tapeMeasure (Produces U h)
```

```lean
/-- SOA's predictive probability `P_L(h' | h) = P_L(h ++ h') / P_L(h)`. -/
noncomputable def cond (U : MonoMachine α) (h h' : List α) : ℝ≥0∞ :=
  M U (h ++ h') / M U h
```

```lean
/-- `U` simulates `T` after reading the prefix `c`: on every tape, `U` run on `c` followed by
the tape eventually produces exactly what `T` produces on the tape. -/
def Simulates (U T : MonoMachine α) (c : List Bool) : Prop :=
  ∀ (ω : Tape) (h : List α),
    (∃ n, h <+: U.run ((Tape.prepend c ω).take n)) ↔ (∃ n, h <+: T.run (ω.take n))
```

```lean
/-- A universal monotone machine: it simulates every monotone machine after some prefix. -/
def Universal (U : MonoMachine α) : Prop :=
  ∀ T : MonoMachine α, ∃ c : List Bool, Simulates U T c
```


## `SOA/Solomonoff/Measure.lean`

```lean
theorem (Solomonoff 1964, Zvonkin–Levin 1970).
* `tapeMeasure_exists_prefix_mem`, `M_eq_tsum_of_programMachine`: Armstrong's
  `P_L(h) = Σ_{q → h} 2^{-|q|}` for a program-then-stream machine over a prefix-free set
  (nonempty `h`), with the instance `M_firstBit_true`.
-/
```

```lean
/-- The tape with its first `k` bits dropped. -/
def Tape.shift (k : ℕ) (ω : Tape) : Tape := fun i => ω (i + k)
```

```lean
lemma Tape.shift_apply (k : ℕ) (ω : Tape) (i : ℕ) : Tape.shift k ω i = ω (i + k) := rfl
```

```lean
lemma Tape.length_take (ω : Tape) (n : ℕ) : (ω.take n).length = n
```

```lean
lemma Tape.getElem_take (ω : Tape) (n i : ℕ) (hi : i < (ω.take n).length) :
    (ω.take n)[i] = ω i
```

```lean
lemma Tape.take_eq_iff {ω : Tape} {n : ℕ} {p : List Bool} :
    ω.take n = p ↔ p.length = n ∧ ∀ i (hi : i < p.length), ω i = p[i]
```

```lean
lemma Tape.take_prefix_take (ω : Tape) {n m : ℕ} (h : n ≤ m) : ω.take n <+: ω.take m
```

```lean
/-- A word of length `≤ n` is a prefix of `ω.take n` iff it is `ω.take` of its length. -/
lemma Tape.prefix_take_iff {ω : Tape} {n : ℕ} {q : List Bool} (hq : q.length ≤ n) :
    q <+: ω.take n ↔ ω.take q.length = q
```

```lean
/-- Two words read off the same tape are comparable. -/
lemma Tape.take_eq_take_prefix {ω : Tape} {q q' : List Bool} (h : ω.take q.length = q)
    (h' : ω.take q'.length = q') : q <+: q' ∨ q' <+: q
```

```lean
lemma Tape.prepend_apply_lt (w : List Bool) (ω : Tape) {i : ℕ} (hi : i < w.length) :
    Tape.prepend w ω i = w[i]
```

```lean
lemma Tape.prepend_apply_add (w : List Bool) (ω : Tape) (i : ℕ) :
    Tape.prepend w ω (i + w.length) = ω i
```

```lean
lemma Tape.take_prepend (w : List Bool) (ω : Tape) :
    (Tape.prepend w ω).take w.length = w
```

```lean
lemma Tape.shift_prepend (w : List Bool) (ω : Tape) :
    Tape.shift w.length (Tape.prepend w ω) = ω
```

```lean
lemma Tape.prepend_shift_of_take_eq {ω : Tape} {w : List Bool} (h : ω.take w.length = w) :
    Tape.prepend w (Tape.shift w.length ω) = ω
```

```lean
lemma Tape.take_prepend_add (w : List Bool) (ω : Tape) (n : ℕ) :
    (Tape.prepend w ω).take (w.length + n) = w ++ ω.take n
```

```lean
/-- The tapes beginning with `w` are exactly the images of `Tape.prepend w`. -/
lemma Tape.image_prepend (w : List Bool) (S : Set Tape) :
    Tape.prepend w '' S = {ω | ω.take w.length = w ∧ Tape.shift w.length ω ∈ S}
```

```lean
/-- Reading `k + m` bits is reading `k` bits and then `m` bits of the shifted tape. -/
lemma Tape.take_add (ω : Tape) (k m : ℕ) :
    ω.take (k + m) = ω.take k ++ (Tape.shift k ω).take m
```

```lean
/-- All `2 ^ n` bit words of length `n`, as an explicit list. -/
def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWords n).flatMap fun w => [false :: w, true :: w]
```

```lean
theorem mem_bitWords {n : ℕ} {w : List Bool} : w ∈ bitWords n ↔ w.length = n
```

```lean
theorem nodup_bitWords (n : ℕ) : (bitWords n).Nodup
```

```lean
theorem length_bitWords (n : ℕ) : (bitWords n).length = 2 ^ n
```

```lean
lemma measurable_shift (k : ℕ) : Measurable (Tape.shift k)
```

```lean
lemma measurable_prepend (w : List Bool) : Measurable (Tape.prepend w)
```

```lean
/-- Any event about the first `n` bits is measurable. -/
lemma measurableSet_take_mem (n : ℕ) (P : Set (List Bool)) :
    MeasurableSet {ω : Tape | ω.take n ∈ P}
```

```lean
lemma measurableSet_take_eq (n : ℕ) (p : List Bool) : MeasurableSet {ω : Tape | ω.take n = p}
```

```lean
lemma measurableSet_produces (U : MonoMachine α) (h : List α) : MeasurableSet (Produces U h)
```

```lean
lemma -/
```

```lean
/-- `coin` is the fair coin: each side has probability `1/2`. -/
theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹
```

```lean
/-- **Split / independence.** The first `k` bits of a fair-coin tape are independent of the rest:
the probability that the tape starts with the word `w` (of length `k`) and its `k`-shift lies in
`S` is `2⁻¹ ^ k * μ S`. -/
theorem tapeMeasure_take_eq_shift_mem {k : ℕ} {w : List Bool} (hc : w.length = k)
    {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k = w ∧ Tape.shift k ω ∈ S} = 2⁻¹ ^ k * tapeMeasure S
```

```lean
/-- The cylinder of a word `p` of length `n` has measure `2⁻¹ ^ n`. -/
theorem tapeMeasure_take_eq {n : ℕ} {p : List Bool} (hp : p.length = n) :
    tapeMeasure {ω | ω.take n = p} = 2⁻¹ ^ n
```

```lean
/-- The tapes beginning with `w`, with the rest in `S`, have measure `2⁻¹ ^ |w| * μ S`. -/
theorem tapeMeasure_image_prepend (w : List Bool) {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure (Tape.prepend w '' S) = 2⁻¹ ^ w.length * tapeMeasure S
```

```lean
/-- **Split, finset version.** For a finite set `P` of words of length `k`, the probability that
the first `k` bits lie in `P` and the `k`-shift lies in `S` is `#P * 2⁻¹ ^ k * μ S`. -/
theorem tapeMeasure_take_mem_shift_mem {k : ℕ} (P : Finset (List Bool))
    (hP : ∀ w ∈ P, w.length = k) {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} = P.card * 2⁻¹ ^ k * tapeMeasure S
```

```lean
/-- The shift is measure preserving. -/
theorem measurePreserving_shift (k : ℕ) :
    MeasurePreserving (Tape.shift k) tapeMeasure tapeMeasure
```

```lean
/-- **Independence of the first `k` bits from the rest**, for an arbitrary set `P` of words. -/
theorem tapeMeasure_take_mem_and_shift_mem (k : ℕ) (P : Set (List Bool)) {S : Set Tape}
    (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} =
      tapeMeasure {ω | ω.take k ∈ P} * tapeMeasure S
```

```lean
/-- The probability that the first `k` bits form a word in `P` is the number of length-`k` words
in `P` times `2⁻¹ ^ k`. -/
theorem tapeMeasure_take_mem (k : ℕ) (P : Set (List Bool)) [DecidablePred (· ∈ P)] :
    tapeMeasure {ω | ω.take k ∈ P} = (bitWords k).countP (· ∈ P) * 2⁻¹ ^ k
```

```lean
theorem produces_nil (U : MonoMachine α) : Produces U [] = Set.univ
```

```lean
theorem M_nil (U : MonoMachine α) : M U [] = 1
```

```lean
theorem M_le_one (U : MonoMachine α) (h : List α) : M U h ≤ 1 := prob_le_one
```

```lean
theorem Produces.mono {U : MonoMachine α} {h h' : List α} (hh : h <+: h') :
    Produces U h' ⊆ Produces U h
```

```lean
theorem M_mono_prefix (U : MonoMachine α) {h h' : List α} (hh : h <+: h') : M U h' ≤ M U h
```

```lean
theorem M_append_le (U : MonoMachine α) (h h' : List α) : M U (h ++ h') ≤ M U h
```

```lean
/-- Output read at two times is comparable: everything produced at time `n` is still there at any
later time. -/
lemma MonoMachine.run_take_prefix (U : MonoMachine α) (ω : Tape) {n m : ℕ} (h : n ≤ m) :
    U.run (ω.take n) <+: U.run (ω.take m)
```

```lean
lemma Produces.disjoint_singleton (U : MonoMachine α) (h : List α) {a b : α} (hab : a ≠ b) :
    Disjoint (Produces U (h ++ [a])) (Produces U (h ++ [b]))
```

```lean
/-- **Semimeasure inequality.** -/
theorem sum_M_append_singleton_le (U : MonoMachine α) (h : List α) (s : Finset α) :
    ∑ a ∈ s, M U (h ++ [a]) ≤ M U h
```

```lean
/-- If `U` simulates `T` after the prefix `w`, then `U` dominates `T` with constant `2⁻¹ ^ |w|`. -/
theorem Simulates.dominates {U T : MonoMachine α} {w : List Bool} (hs : Simulates U T w)
    (h : List α) : 2⁻¹ ^ w.length * M T h ≤ M U h
```

```lean
/-- A universal machine dominates every machine up to a nonzero multiplicative constant. -/
theorem Universal.dominates {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, C * M T h ≤ M U h
```

```lean
/-- Two universal machines dominate each other up to nonzero constants. -/
theorem Universal.mutual_dominance {U V : MonoMachine α} (hU : Universal U) (hV : Universal V) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, C * M U h ≤ M V h ∧ C * M V h ≤ M U h
```

```lean
/-- For a prefix-free set `D` of programs and any property `R` of programs, the probability that
the tape begins with a program in `D` having property `R` is `Σ_{q ∈ D, R q} 2^{-|q|}`. -/
theorem tapeMeasure_exists_prefix_mem {D : Set (List Bool)} (hD : IsPrefixFree D)
    (R : List Bool → Prop) [DecidablePred R] :
    tapeMeasure {ω | ∃ q ∈ D, ω.take q.length = q ∧ R q} =
      ∑' q : D, if R q then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length else 0
```

```lean
/-- `U` is a *program-then-stream* machine for the program set `D` with outputs `out`: while its
input contains no complete program from `D` it outputs nothing, and once its input `p` begins with
a program `q ∈ D` its output is `out q (p.length - q.length)`, the output of program `q` after
`p.length - q.length` further steps (the further input bits only serve as a clock). Program `q`
*outputs* `h` (Armstrong's `q → h`) when `∃ n, h <+: out q n`. -/
def IsProgramMachine (U : MonoMachine α) (D : Set (List Bool)) (out : List Bool → ℕ → List α) :
    Prop :=
  ∀ p : List Bool, (∀ q ∈ D, q <+: p → U.run p = out q (p.length - q.length)) ∧
    ((∀ q ∈ D, ¬ q <+: p) → U.run p = [])
```

```lean
/-- **Armstrong's `P_L`.** For a program-then-stream machine over a prefix-free program set `D`,
`M U h = Σ_{q ∈ D, q → h} 2^{-|q|}` for every nonempty `h`. (For `h = []` the left side is `1`
while the right side is the Kraft sum `Σ_{q ∈ D} 2^{-|q|} ≤ 1`.) -/
theorem M_eq_tsum_of_programMachine {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hD : IsPrefixFree D) (hU : IsProgramMachine U D out)
    {h : List α} (hh : h ≠ []) :
    M U h = ∑' q : D,
      if ∃ n, h <+: out q n then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length else 0
```

```lean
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
```

```lean
theorem isPrefixFree_bits : IsPrefixFree ({[false], [true]} : Set (List Bool))
```

```lean
theorem isProgramMachine_firstBit :
    IsProgramMachine firstBit {[false], [true]} (fun q _ => q)
```

```lean
/-- `M_eq_tsum_of_programMachine` at work: `firstBit` outputs a word beginning with `true` with
probability `1/2`. -/
theorem M_firstBit_true : M firstBit [true] = 2⁻¹
```


## `SOA/Solomonoff/Universal.lean`

```lean
class of universal machines is therefore not empty, and it is
  not everything: `Audit.lean` shows a silent machine is not universal.
```

```lean
theorem Tape.take_succ (ω : Tape) (n : ℕ) : ω.take (n + 1) = ω.take n ++ [ω n]
```

```lean
theorem Tape.take_take (ω : Tape) {n m : ℕ} (h : n ≤ m) : (ω.take m).take n = ω.take n
```

```lean
/-- Self-delimiting header naming the code with number `k`. -/
def header (k : ℕ) : List Bool := List.replicate k true ++ [false]
```

```lean
/-- Run code number `k` for `m` steps on input `q`, decoding a halting result as a list. -/
def cand (k m : ℕ) (q : List Bool) : Option (List α) :=
  (Code.evaln m (ofNat Code k) (encode q)).bind (decode (α := List α))
```

```lean
/-- One simulation step on the input `r` read so far (after the header): at budget `|r|`, try
the prefix of length `(unpair |r|).1`, and adopt its result only if it extends `out`. -/
def simStep (k : ℕ) (r : List Bool) (out : List α) : List α :=
  Option.casesOn (cand (α := α) k r.length (r.take r.length.unpair.1)) out fun y =>
    if encode (y.take out.length) = encode out then y else out
```

```lean
/-- Machine state: (header count, still in header?, simulated input, output). -/
abbrev State (α : Type) := ℕ × Bool × List Bool × List α
```

```lean
/-- Transition on one input bit. -/
def step (s : State α) (b : Bool) : State α :=
  bif s.2.1 then (bif b then (s.1 + 1, true, s.2.2.1, s.2.2.2) else (s.1, false, s.2.2.1, s.2.2.2))
  else (s.1, false, s.2.2.1 ++ [b], simStep s.1 (s.2.2.1 ++ [b]) s.2.2.2)
```

```lean
/-- Initial state. -/
def init : State α := (0, true, [], [])
```

```lean
/-- The universal machine's run function. -/
def urun (p : List Bool) : List α := (p.foldl step (init (α := α))).2.2.2
```

```lean
theorem simStep_extends (k : ℕ) (r : List Bool) (out : List α) : out <+: simStep k r out
```

```lean
theorem step_extends (s : State α) (b : Bool) : s.2.2.2 <+: (step s b).2.2.2
```

```lean
theorem foldl_extends (s : State α) (t : List Bool) : s.2.2.2 <+: (t.foldl step s).2.2.2
```

```lean
theorem urun_mono (p q : List Bool) (h : p <+: q) : urun (α := α) p <+: urun q
```

```lean
theorem cand_primrec :
    Primrec fun a : ℕ × ℕ × List Bool => cand (α := α) a.1 a.2.1 a.2.2
```

```lean
theorem simStep_primrec :
    Primrec fun a : ℕ × List Bool × List α => simStep a.1 a.2.1 a.2.2
```

```lean
theorem step_primrec : Primrec₂ (step (α := α))
```

```lean
theorem urun_primrec : Primrec (urun (α := α))
```

```lean
theorem foldl_header (n k : ℕ) (r : List Bool) (o : List α) :
    (header k).foldl step ((n, true, r, o) : State α) = (n + k, false, r, o)
```

```lean
theorem foldl_sim (k : ℕ) (w : List Bool) :
    ∃ o : List α, w.foldl step ((k, false, [], []) : State α) = (k, false, w, o)
```

```lean
theorem urun_header_append (k : ℕ) (w : List Bool) :
    urun (α := α) (header k ++ w) = (w.foldl step ((k, false, [], []) : State α)).2.2.2
```

```lean
theorem urun_header (k : ℕ) : urun (α := α) (header k) = []
```

```lean
theorem urun_header_concat (k : ℕ) (w : List Bool) (b : Bool) :
    urun (α := α) (header k ++ (w ++ [b])) = simStep k (w ++ [b]) (urun (header k ++ w))
```

```lean
/-- `T.run` as a function on codes: decode a list of bits, run `T`, encode the output. -/
def runCode (n : ℕ) : ℕ := encode (T.run ((decode (α := List Bool) n).getD []))
```

```lean
theorem runCode_computable : Computable (runCode T)
```

```lean
theorem exists_code : ∃ c : Code, ∀ n, Code.eval c n = Part.some (runCode T n)
```

```lean
theorem cand_sound {m : ℕ} {q : List Bool} {y : List α} (h : cand (encode c) m q = some y) :
    y = T.run q
```

```lean
theorem cand_complete (q : List Bool) :
    ∃ s, ∀ m, s ≤ m → cand (encode c) m q = some (T.run q)
```

```lean
theorem sim_prefix (w : List Bool) : urun (α := α) (header (encode c) ++ w) <+: T.run w
```

```lean
theorem sim_complete (ω : Tape) (n : ℕ) :
    ∃ m, T.run (ω.take n) <+: urun (α := α) (header (encode c) ++ ω.take m)
```

```lean
/-- The universal monotone machine over output alphabet `α`. -/
def universalMachine (α : Type) [Primcodable α] : MonoMachine α where
  run := urun
  mono := urun_mono
  comp := urun_primrec.to_comp
```

```lean
/-- `universalMachine α` simulates `T` after the header naming any code of `T.run`. -/
theorem universalMachine_simulates (T : MonoMachine α) {c : Code}
    (hc : ∀ n, Code.eval c n = Part.some (runCode T n)) :
    Simulates (universalMachine α) T (header (encode c))
```

```lean
theorem universalMachine_universal (α : Type) [Primcodable α] :
    Universal (universalMachine α)
```

```lean
theorem exists_universal (α : Type) [Primcodable α] : ∃ U : MonoMachine α, Universal U
```


## `SOA/Solomonoff/PrefixUniversal.lean`

```lean
/-- On a tape that is constantly `false` after `w`, the first `w.length + m` bits are `w` followed
by `m` zeros. -/
theorem Tape.take_prepend_false (w : List Bool) (m : ℕ) :
    (Tape.prepend w fun _ => false).take (w.length + m) = w ++ List.replicate m false
```

```lean
/-- For a program-then-stream machine the output read off a tape depends only on the program at
the start of the tape. -/
theorem IsProgramMachine.produces_iff {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {q : List Bool} (hq : q ∈ D)
    {ω ω' : Tape} (h : ω.take q.length = q) (h' : ω'.take q.length = q) (x : List α) :
    (∃ n, x <+: U.run (ω.take n)) ↔ ∃ n, x <+: U.run (ω'.take n)
```

```lean
/-- The machine that copies its input, writing `f b` for each bit `b`. -/
def mapMachine (f : Bool → α) : MonoMachine α where
  run p := p.map f
  mono := by
    rintro p q ⟨t, rfl⟩
    exact ⟨t.map f, (List.map_append ..).symm⟩
  comp := (Primrec.list_map Primrec.id ((Primrec.dom_bool f).comp Primrec.snd).to₂).to_comp
```

```lean
/-- A program-then-stream machine simulates the copy machine after no prefix `c`: the copy
machine's output depends on every bit of the tape. -/
theorem IsProgramMachine.not_simulates_mapMachine {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {a b : α} (hab : a ≠ b)
    (c : List Bool) : ¬ Simulates U (mapMachine fun x => bif x then a else b) c
```

```lean
/-- **No program-then-stream machine is universal** (for an alphabet with two letters). -/
theorem IsProgramMachine.not_universal {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {a b : α} (hab : a ≠ b) :
    ¬ Universal U := fun hUniv =>
  let ⟨c, hc⟩ := hUniv (mapMachine fun x => bif x then a else b)
  hU.not_simulates_mapMachine hab c hc
```

```lean
/-- `firstOutputAux W p n`: the least `i < n` such that `W` outputs something on `p.take i`. -/
def firstOutputAux (W : MonoMachine α) (p : List Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => Option.casesOn (firstOutputAux W p n)
      (bif (W.run (p.take n)).head?.isSome then some n else none) some
```

```lean
theorem firstOutputAux_spec (W : MonoMachine α) (p : List Bool) (n : ℕ) :
    (firstOutputAux W p n = none ↔ ∀ j < n, W.run (p.take j) = []) ∧
      ∀ i, firstOutputAux W p n = some i ↔
        i < n ∧ W.run (p.take i) ≠ [] ∧ ∀ j < i, W.run (p.take j) = []
```

```lean
/-- The length of the shortest prefix of `p` on which `W` outputs something, if any. -/
def firstOutput (W : MonoMachine α) (p : List Bool) : Option ℕ :=
  firstOutputAux W p (p.length + 1)
```

```lean
theorem firstOutput_eq_none_iff {W : MonoMachine α} {p : List Bool} :
    firstOutput W p = none ↔ ∀ j ≤ p.length, W.run (p.take j) = []
```

```lean
theorem firstOutput_eq_some_iff {W : MonoMachine α} {p : List Bool} {i : ℕ} :
    firstOutput W p = some i ↔
      i ≤ p.length ∧ W.run (p.take i) ≠ [] ∧ ∀ j < i, W.run (p.take j) = []
```

```lean
/-- The programs of `progMachine W`: the shortest inputs on which `W` outputs something. -/
def firstOutputs (W : MonoMachine α) : Set (List Bool) :=
  {q | W.run q ≠ [] ∧ ∀ j < q.length, W.run (q.take j) = []}
```

```lean
theorem isPrefixFree_firstOutputs (W : MonoMachine α) : IsPrefixFree (firstOutputs W)
```

```lean
theorem firstOutput_eq_length {W : MonoMachine α} {p q : List Bool} (hq : q ∈ firstOutputs W)
    (hqp : q <+: p) : firstOutput W p = some q.length
```

```lean
/-- The run function of `progMachine W`: nothing until `W`'s first output, on the shortest prefix
`q` of the input where it appears; from then on, `W` run on `q` followed by zeros, one zero per
further input bit. -/
def progRun (W : MonoMachine α) (p : List Bool) : List α :=
  Option.casesOn (firstOutput W p) [] fun i =>
    W.run (p.take i ++ List.replicate (p.length - i) false)
```

```lean
theorem progRun_of_firstOutput {W : MonoMachine α} {p : List Bool} {i : ℕ}
    (h : firstOutput W p = some i) :
    progRun W p = W.run (p.take i ++ List.replicate (p.length - i) false)
```

```lean
theorem progRun_of_firstOutput_none {W : MonoMachine α} {p : List Bool}
    (h : firstOutput W p = none) : progRun W p = []
```

```lean
theorem replicate_prefix_replicate {β : Type*} (b : β) {m m' : ℕ} (h : m ≤ m') :
    List.replicate m b <+: List.replicate m' b
```

```lean
theorem progRun_mono (W : MonoMachine α) (p p' : List Bool) (h : p <+: p') :
    progRun W p <+: progRun W p'
```

```lean
theorem firstOutput_computable (W : MonoMachine α) : Computable (firstOutput W)
```

```lean
theorem progRun_computable (W : MonoMachine α) : Computable (progRun W)
```

```lean
/-- **Program-then-stream form of a monotone machine.** It waits for `W`'s first output, takes
the input read so far as its program, and afterwards ignores the tape, feeding `W` zeros. -/
def progMachine (W : MonoMachine α) : MonoMachine α where
  run := progRun W
  mono := progRun_mono W
  comp := progRun_computable W
```

```lean
/-- `progMachine W` is a program-then-stream machine over the prefix-free set `firstOutputs W`;
program `q` streams `W`'s output on `q` followed by zeros. -/
theorem isProgramMachine_progMachine (W : MonoMachine α) :
    IsProgramMachine (progMachine W) (firstOutputs W)
      (fun q n => W.run (q ++ List.replicate n false))
```

```lean
/-- **`progMachine` keeps simulations of program-then-stream machines.** Suppose `W` simulates a
program-then-stream machine `T` after `c`, never outputs more on `c ++ w` than `T` does on `w`,
and outputs nothing on `c` itself. Then `progMachine W` simulates `T` after `c` too. -/
theorem progMachine_simulates {W T : MonoMachine α} {c : List Bool} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) (hWT : Simulates W T c)
    (hlag : ∀ w, W.run (c ++ w) <+: T.run w) (hc : W.run c = []) :
    Simulates (progMachine W) T c
```

```lean
/-- The universal program-then-stream machine: `progMachine` of `universalMachine α`. -/
def prefixUniversalMachine (α : Type) [Primcodable α] : MonoMachine α :=
  progMachine (universalMachine α)
```

```lean
/-- Its programs: Armstrong's universal prefix-free language `L`. -/
def prefixUniversalPrograms (α : Type) [Primcodable α] : Set (List Bool) :=
  firstOutputs (universalMachine α)
```

```lean
theorem isPrefixFree_prefixUniversalPrograms : IsPrefixFree (prefixUniversalPrograms α)
```

```lean
theorem isProgramMachine_prefixUniversalMachine :
    IsProgramMachine (prefixUniversalMachine α) (prefixUniversalPrograms α)
      (fun q n => (universalMachine α).run (q ++ List.replicate n false))
```

```lean
/-- **Universality among program-then-stream machines.** `prefixUniversalMachine α` simulates,
on every tape, every program-then-stream machine. -/
theorem prefixUniversalMachine_simulates {T : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) :
    ∃ c, Simulates (prefixUniversalMachine α) T c
```

```lean
/-- **`P_L` for the universal language.** For nonempty `h`, `M` of the universal
program-then-stream machine is Armstrong's `Σ_{q ∈ L, q → h} 2^{-|q|}` over its prefix-free
program set `L = prefixUniversalPrograms α`. -/
theorem M_prefixUniversalMachine {h : List α} (hh : h ≠ []) :
    M (prefixUniversalMachine α) h = ∑' q : prefixUniversalPrograms α,
      if ∃ n, h <+: (universalMachine α).run (q ++ List.replicate n false) then
        (2⁻¹ : ENNReal) ^ (q : List Bool).length else 0
```

```lean
/-- The universal `P_L` dominates `P_{L'}` of every program-then-stream machine. -/
theorem prefixUniversalMachine_dominates {T : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) :
    ∃ C : ENNReal, C ≠ 0 ∧ ∀ h, C * M T h ≤ M (prefixUniversalMachine α) h
```

```lean
/-- It is not universal in the frozen sense: it cannot simulate the copy machine. -/
theorem prefixUniversalMachine_not_universal : ¬ Universal (prefixUniversalMachine Bool)
```


## `SOA/Solomonoff/Audit.lean`

```lean
/-- The machine that never outputs anything (`silentMachine` over `Bool`). -/
def silent : MonoMachine Bool := silentMachine Bool
```

```lean
/-- The machine that outputs `[true]` on every input. -/
def alwaysTrue : MonoMachine Bool :=
  ⟨fun _ => [true], fun _ _ _ => List.prefix_refl _, Computable.const _⟩
```

```lean
theorem silent_not_universal : ¬ Universal silent
```


## `SOA/Solomonoff/Combinators.lean`

```lean
/-- Prepending `c ++ d` is prepending `d` and then `c`. -/
theorem Tape.prepend_append (c d : List Bool) (ω : Tape) :
    Tape.prepend (c ++ d) ω = Tape.prepend c (Tape.prepend d ω)
```

```lean
/-- The first `n ≤ c.length` bits of `c` prepended to `ω` are the first `n` bits of `c`. -/
theorem Tape.take_prepend_of_le (c : List Bool) (ω : Tape) {n : ℕ} (hn : n ≤ c.length) :
    (Tape.prepend c ω).take n = c.take n
```

```lean
/-- Simulation composes: prefixes concatenate. -/
theorem Simulates.trans {U V T : MonoMachine α} {c d : List Bool}
    (hUV : Simulates U V c) (hVT : Simulates V T d) : Simulates U T (c ++ d)
```

```lean
/-- A machine that simulates a universal machine is universal. -/
theorem Simulates.universal {U V : MonoMachine α} {c : List Bool}
    (hUV : Simulates U V c) (hV : Universal V) : Universal U
```

```lean
/-- The run function of the switch machine. -/
def switchRun (k : ℕ) (U D : MonoMachine α) (p : List Bool) : List α :=
  if p.length < k then []
  else if p.take k = List.replicate k false then U.run (p.drop k)
  else D.run (p.drop k)
```

```lean
theorem switchRun_mono (k : ℕ) (U D : MonoMachine α) (p q : List Bool) (hpq : p <+: q) :
    switchRun k U D p <+: switchRun k U D q
```

```lean
theorem switchRun_computable (k : ℕ) (U D : MonoMachine α) :
    Computable (switchRun k U D)
```

```lean
/-- The switch machine: after `k` zeros run `U`, after any other `k` bits run `D`. -/
def switch (k : ℕ) (U D : MonoMachine α) : MonoMachine α where
  run := switchRun k U D
  mono := switchRun_mono k U D
  comp := switchRun_computable k U D
```

```lean
theorem switch_run (k : ℕ) (U D : MonoMachine α) (p : List Bool) :
    (switch k U D).run p = switchRun k U D p := rfl
```

```lean
/-- On `c ++ q` with `c` of length `k`, the switch machine dispatches on `c` and runs on `q`. -/
theorem switch_run_append (k : ℕ) (U D : MonoMachine α) (c q : List Bool) (hc : c.length = k) :
    (switch k U D).run (c ++ q) =
      if c = List.replicate k false then U.run q else D.run q
```

```lean
theorem switch_run_of_lt (k : ℕ) (U D : MonoMachine α) (p : List Bool) (hp : p.length < k) :
    (switch k U D).run p = []
```

```lean
/-- The switch machine simulates `U` after `k` zeros. -/
theorem switch_simulates (k : ℕ) (U D : MonoMachine α) :
    Simulates (switch k U D) U (List.replicate k false)
```

```lean
/-- Every switch machine built on a universal `U` is universal. -/
theorem switch_universal (k : ℕ) {U : MonoMachine α} (D : MonoMachine α) (hU : Universal U) :
    Universal (switch k U D)
```

```lean
/-- An instance of `switch_universal`: `switch k` on the universal machine. -/
theorem switch_universal_universalMachine (k : ℕ) (D : MonoMachine α) :
    Universal (switch k (universalMachine α) D)
```

```lean
/-- The machine that never outputs anything. -/
def silentMachine (α : Type) [Primcodable α] : MonoMachine α :=
  ⟨fun _ => [], fun _ _ _ => List.prefix_rfl, Computable.const _⟩
```

```lean
/-- The universality hypothesis of `switch_universal` is needed: switching between two silent
machines gives a silent machine, which is not universal for a nonempty alphabet. -/
theorem switch_not_universal (k : ℕ) [Inhabited α] :
    ¬ Universal (switch k (silentMachine α) (silentMachine α))
```


## `SOA/Solomonoff/LDependence.lean`

```lean
/-- The tapes on which `switch k U D` produces `h`: those starting with `k` zeros whose shift
makes `U` produce `h`, and the others, whose shift makes `D` produce `h`. -/
theorem produces_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    Produces (switch k U D) h =
      {ω | ω.take k ∈ ({List.replicate k false} : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces U h} ∪
      {ω | ω.take k ∈ ({List.replicate k false}ᶜ : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces D h}
```

```lean
/-- The semimeasure of the switch machine is the `2⁻¹ ^ k`-mixture of those of `U` and `D`. -/
theorem M_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    M (switch k U D) h = 2⁻¹ ^ k * M U h + (1 - 2⁻¹ ^ k) * M D h
```

```lean
/-- A `2⁻¹ ^ k`-mixture of `x` and `y` tends to `y`. -/
theorem tendsto_inv_two_pow_mix (x y : ℝ≥0∞) (hx : x ≠ ⊤) :
    Tendsto (fun k : ℕ => 2⁻¹ ^ k * x + (1 - 2⁻¹ ^ k) * y) atTop (𝓝 y)
```

```lean
/-- **Universality does not constrain finite conditional predictions.** For any machines
`U` and `D` and any history `h` that `D` gives positive weight, the switch machines
`switch k U D` predict `h'` after `h` with probability tending to `D`'s prediction. -/
theorem tendsto_cond_switch (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h'))
```

```lean
/-- Headline, packaged: when `U` is universal, every `switch k U D` is universal and their
conditional predictions converge to `D`'s. -/
theorem universal_cond_unconstrained {U : MonoMachine α} (hU : Universal U)
    (D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    (∀ k, Universal (switch k U D)) ∧
      Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h'))
```

```lean
/-- Perturbing the numerator and denominator of `X / Y` by an `A`-mixture moves it by at most
`2 * A / Y`. -/
theorem abs_mix_div_sub_div_le {A x y X Y : ℝ} (hA0 : 0 < A) (hA : A ≤ 1 / 2) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hX0 : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) :
    |(A * x + (1 - A) * X) / (A * y + (1 - A) * Y) - X / Y| ≤ 2 * A / Y
```

```lean
/-- **Quantitative headline.** For `k ≥ 1` the switch machine's conditional prediction is within
`2 * 2⁻¹ ^ k / M D h` of `D`'s (as real numbers). So `2 * 2⁻¹ ^ k < ε * M D h` gives error `< ε`. -/
theorem cond_switch_error (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    |(cond (switch k U D) h h').toReal - (cond D h h').toReal| ≤
      2 * (2⁻¹ : ℝ) ^ k / (M D h).toReal
```


## `SOA/Solomonoff/Semicomputable.lean`

```lean
theorem primrec_bitWords : Primrec bitWords
```

```lean
/-- Counting the elements of a computable list that pass a computable test is computable. -/
theorem Computable.list_countP {β γ : Type} [Primcodable β] [Primcodable γ] [Inhabited γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun b => (f b).countP (p b)
```

```lean
/-- `f : β → ℝ≥0∞` is *lower semicomputable*: it is the pointwise supremum of an increasing
sequence of nonnegative rationals `num / den`, the pairs `(num, den)` computed by a computable
function of the argument and the stage. -/
def LowerSemicomputable {β : Type} [Primcodable β] (f : β → ℝ≥0∞) : Prop :=
  ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧
    (∀ b, Monotone fun n => ((q b n).1 : ℝ≥0∞) / (q b n).2) ∧
    ∀ b, f b = ⨆ n, ((q b n).1 : ℝ≥0∞) / (q b n).2
```

```lean
/-- The number of length-`n` inputs `p` on which `U.run p` begins with `h`. -/
def prefixCount (U : MonoMachine α) (h : List α) (n : ℕ) : ℕ :=
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  (bitWords n).countP fun p => decide (h <+: U.run p)
```

```lean
theorem computable_prefixCount (U : MonoMachine α) : Computable₂ (prefixCount U)
```

```lean
/-- The tapes on which `U` has output a word beginning with `h` after reading `n` bits. -/
theorem tapeMeasure_prefix_run (U : MonoMachine α) (h : List α) (n : ℕ) :
    tapeMeasure {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} = prefixCount U h n * 2⁻¹ ^ n
```

```lean
theorem monotone_setOf_prefix_run (U : MonoMachine α) (h : List α) :
    Monotone fun n => {ω : Tape | ω.take n ∈ {p | h <+: U.run p}}
```

```lean
theorem monotone_prefixCount_mul (U : MonoMachine α) (h : List α) :
    Monotone fun n => (prefixCount U h n : ℝ≥0∞) * 2⁻¹ ^ n := fun n m hnm => by
  simp only [← tapeMeasure_prefix_run]
  exact measure_mono (monotone_setOf_prefix_run U h hnm)
```

```lean
/-- `M U h` is the increasing limit of the dyadic approximations `prefixCount U h n * 2⁻¹ ^ n`. -/
theorem M_eq_iSup_prefixCount (U : MonoMachine α) (h : List α) :
    M U h = ⨆ n, (prefixCount U h n : ℝ≥0∞) * 2⁻¹ ^ n
```

```lean
/-- **Lower semicomputability of `M`** (Zvonkin–Levin): for every monotone machine `U`, the
function `h ↦ M U h` is lower semicomputable. -/
theorem lowerSemicomputable_M (U : MonoMachine α) : LowerSemicomputable (M U)
```


## `SOA/Solomonoff/Convergence.lean`

```lean
theorem (binary alphabet)
```

```lean
/-- **Binary Pinsker inequality.** -/
theorem two_mul_sq_le_binaryKL {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 < z)
    (hz1 : z < 1) :
    2 * (y - z) ^ 2 ≤ y * log (y / z) + (1 - y) * log ((1 - y) / (1 - z))
```

```lean
/-- Binary Pinsker against a subprobability `(z₀, z₁)`, `z₀ + z₁ ≤ 1`: the relative entropy of
`(y₀, y₁)` (a probability) is at least `2 (y₀ - z₀)²`. Every `y_b > 0` needs `z_b > 0`. -/
theorem two_mul_sq_le_kl_sub {y₀ y₁ z₀ z₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy : y₀ + y₁ = 1)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz : z₀ + z₁ ≤ 1) (h₀ : 0 < y₀ → 0 < z₀)
    (h₁ : 0 < y₁ → 0 < z₁) :
    2 * (y₀ - z₀) ^ 2 ≤ y₀ * log (y₀ / z₀) + y₁ * log (y₁ / z₁)
```

```lean
/-- A probability measure on binary sequences, given by its values on cylinders. -/
structure IsBitMeasure (μ : List Bool → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  nil : μ [] = 1
  additive : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x
```

```lean
/-- A semimeasure on binary sequences. -/
structure IsBitSemimeasure (ν : List Bool → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  nil_le : ν [] ≤ 1
  superadditive : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x
```

```lean
/-- The predicted probability that `false` follows `x`. -/
noncomputable def condFalse (ν : List Bool → ℝ) (x : List Bool) : ℝ := ν (x ++ [false]) / ν x
```

```lean
/-- The set of bit words of length `t`. -/
def wordsOfLength (t : ℕ) : Finset (List Bool) := (bitWords t).toFinset
```

```lean
theorem mem_wordsOfLength {t : ℕ} {x : List Bool} : x ∈ wordsOfLength t ↔ x.length = t
```

```lean
/-- The `μ`-expected squared difference of the two predictions at step `t`. -/
noncomputable def expectedSqError (μ ν : List Bool → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength t, μ x * (condFalse μ x - condFalse ν x) ^ 2
```

```lean
/-- Expected log-likelihood ratio of `μ` against `ν` on the first `n` bits. -/
noncomputable def logRatio (μ ν : List Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength n, μ x * log (μ x / ν x)
```

```lean
/-- A sum over words of length `n + 1` is a sum over words of length `n` and the next bit. -/
theorem sum_wordsOfLength_succ (f : List Bool → ℝ) (n : ℕ) :
    ∑ x ∈ wordsOfLength (n + 1), f x =
      ∑ w ∈ wordsOfLength n, (f (w ++ [false]) + f (w ++ [true]))
```

```lean
theorem sum_wordsOfLength_measure {μ : List Bool → ℝ} (hμ : IsBitMeasure μ) (n : ℕ) :
    ∑ x ∈ wordsOfLength n, μ x = 1
```

```lean
theorem -/
```

```lean
/-- One step of the chain rule, with Pinsker: at a word of `μ`-mass `m₀ + m₁` and `ν`-mass
`v ≥ v₀ + v₁`. -/
theorem kl_step {m₀ m₁ v₀ v₁ v : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hv₀ : 0 ≤ v₀)
    (hv₁ : 0 ≤ v₁) (hv : v₀ + v₁ ≤ v) (h₀ : 0 < m₀ → 0 < v₀) (h₁ : 0 < m₁ → 0 < v₁)
    (hpos : 0 < m₀ + m₁ → 0 < v) :
    (m₀ + m₁) * log ((m₀ + m₁) / v) + (m₀ + m₁) * (2 * (m₀ / (m₀ + m₁) - v₀ / v) ^ 2) ≤
      m₀ * log (m₀ / v₀) + m₁ * log (m₁ / v₁)
```

```lean
theorem logRatio_succ_ge {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (t : ℕ) :
    logRatio μ ν t + 2 * expectedSqError μ ν t ≤ logRatio μ ν (t + 1)
```

```lean
theorem logRatio_le {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ) {c : ℝ} (hc : 0 < c)
    (hdom : ∀ x, c * μ x ≤ ν x) (n : ℕ) : logRatio μ ν n ≤ log (1 / c)
```

```lean
theorem logRatio_zero_nonneg {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    0 ≤ logRatio μ ν 0
```

```lean
/-- **Solomonoff's convergence theorem** (binary, finite-horizon form). If the semimeasure `ν`
dominates the measure `μ` with constant `c > 0`, the expected squared prediction errors summed
over any horizon are at most `log(1/c) / 2`. -/
theorem sum_expectedSqError_le {μ ν : List Bool → ℝ} (hμ : IsBitMeasure μ)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (n : ℕ) :
    ∑ t ∈ Finset.range n, expectedSqError μ ν t ≤ log (1 / c) / 2
```

```lean
theorem isBitSemimeasure_M (U : MonoMachine Bool) : IsBitSemimeasure fun x => (M U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le
```

```lean
/-- **Convergence for `M`.** If `U` simulates `T` after a `K`-bit prefix and `T` computes a
probability measure (`M T` is additive), then `M U` predicts `M T`'s next bit with expected
squared errors summing to at most `K * log 2 / 2`, over every horizon. -/
theorem sum_expectedSqError_M_le {U T : MonoMachine Bool} {w : List Bool} (hs : Simulates U T w)
    (hT : IsBitMeasure fun x => (M T x).toReal) (n : ℕ) :
    ∑ t ∈ Finset.range n,
        expectedSqError (fun x => (M T x).toReal) (fun x => (M U x).toReal) t ≤
      w.length * log 2 / 2
```

```lean
/-- The machine that copies its input to its output. -/
def copyMachine : MonoMachine Bool where
  run p := p
  mono _ _ h := h
  comp := Computable.id
```

```lean
theorem M_copyMachine (x : List Bool) : M copyMachine x = 2⁻¹ ^ x.length
```

```lean
theorem isBitMeasure_M_copy : IsBitMeasure fun x => (M copyMachine x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil
```

```lean
/-- The convergence theorem is not vacuous: a universal machine's predictions of fair coin flips
have summed expected squared error bounded by a constant. -/
theorem exists_bound_universal_copy :
    ∃ K : ℕ, ∀ n, ∑ t ∈ Finset.range n,
        expectedSqError (fun x => (M copyMachine x).toReal)
          (fun x => (M (universalMachine Bool) x).toReal) t ≤ K * log 2 / 2
```


## `SOA/Solomonoff/Incubator.lean`

```lean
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
```

```lean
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
```

```lean
/-- The room-plaque observation for room `r` (`true` is room `A`). -/
def label (r : Bool) : Obs := if r then labelA else labelB
```

```lean
/-- The coin reveal (`true` is heads). -/
def reveal (c : Bool) : Obs := if c then heads else tails
```

```lean
/-- Little-endian value of a bit list. -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b n => b.toNat + 2 * n) 0
```

```lean
/-- Room label, then the coin reveal (Stuart's Figure 1 shape). -/
def lateReveal (r c : Bool) : List Obs := [wake, label r, reveal c]
```

```lean
/-- The coin reveal comes before the room label. -/
def earlyReveal (r c : Bool) : List Obs := [wake, reveal c, label r]
```

```lean
/-- Slot bridge, index bit `i` names a room; output its occupant, or nothing if it is empty.
`c` is the coin (`true` = heads), `s` the auxiliary variable (the room heads-Beauty is in). -/
def slotOut (life : Bool → Bool → List Obs) (c s i : Bool) : List Obs :=
  if c = true ∧ s ≠ i then [] else life i c
```

```lean
/-- Census bridge: pick uniformly among the subjects who exist. In a heads world there is one
subject (room `s`) and the index bit is not used; in a tails world it picks the room. -/
def censusOut (life : Bool → Bool → List Obs) (c s i : Bool) : List Obs :=
  if c = true then life s c else life i c
```

```lean
/-- What a full window of `j + 3` bits outputs: coin `c`, auxiliary `s`, bridge number `x`
(slot if `x < m`, census if `m ≤ x < m + k`, otherwise not an experimental stream), index `i`. -/
def decode (life : Bool → Bool → List Obs) (m k : ℕ) (c s : Bool) (x : ℕ) (i : Bool) : List Obs :=
  if x < m then slotOut life c s i else if x < m + k then censusOut life c s i else []
```

```lean
/-- The bridge number: bits `2, …, j + 1` of the input, little-endian. -/
def bridgeBits (j : ℕ) (p : List Bool) : ℕ := bitsVal ((p.drop 2).take j)
```

```lean
/-- The incubator machine's run on an input prefix: nothing until `j + 3` bits are read. -/
def incRun (life : Bool → Bool → List Obs) (j m k : ℕ) (p : List Bool) : List Obs :=
  if j + 3 ≤ p.length then
    decode life m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p) (p.getD (j + 2) false)
  else []
```

```lean
theorem incRun_mono (life : Bool → Bool → List Obs) (j m k : ℕ) (p q : List Bool) (hpq : p <+: q) :
    incRun life j m k p <+: incRun life j m k q
```

```lean
theorem incRun_primrec (life : Bool → Bool → List Obs) (j m k : ℕ) :
    Primrec (incRun life j m k)
```

```lean
/-- **An incubator machine.** Reads the coin, the auxiliary variable, `j` bridge bits and an
index bit (the first `j + 3` bits), then outputs the life `life r c` of the observer its bridge
picks, or nothing at all when the slot bridge names an empty room. Slot weight `a = m / 2^j`,
census weight `c = k / 2^j`; the other `2^j - m - k` bridge numbers output nothing. -/
def incubatorWith (life : Bool → Bool → List Obs) (j m k : ℕ) : MonoMachine Obs where
  run := incRun life j m k
  mono := incRun_mono life j m k
  comp := (incRun_primrec life j m k).to_comp
```

```lean
/-- The first `K` bits of a tape, as a function on `Fin K`. -/
def window (K : ℕ) (ω : Tape) : Fin K → Bool := fun i => ω i
```

```lean
/-- The measure of an event that depends only on the first `K` bits: each window has
weight `2⁻¹ ^ K` (from `tapeMeasure_take_mem_shift_mem`). -/
theorem tapeMeasure_window (K : ℕ) (P : (Fin K → Bool) → Prop) [DecidablePred P] :
    tapeMeasure {ω | P (window K ω)} = ∑ w, if P w then (2⁻¹ : ℝ≥0∞) ^ K else 0
```

```lean
/-- The bridge number of a tape: bits `2, …, j + 1`, little-endian. -/
def tapeVal (j : ℕ) (ω : Tape) : ℕ := ∑ t : Fin j, (ω (t + 2)).toNat * 2 ^ (t : ℕ)
```

```lean
theorem bitsVal_ofFn (j : ℕ) (g : Fin j → Bool) :
    bitsVal (List.ofFn g) = ∑ t : Fin j, (g t).toNat * 2 ^ (t : ℕ)
```

```lean
theorem getD_take (ω : Tape) {n i : ℕ} (hi : i < n) : (ω.take n).getD i false = ω i
```

```lean
theorem bridgeBits_take (j : ℕ) (ω : Tape) {n : ℕ} (hn : j + 2 ≤ n) :
    bridgeBits j (ω.take n) = tapeVal j ω
```

```lean
theorem incRun_take (life : Bool → Bool → List Obs) (j m k : ℕ) (ω : Tape) {n : ℕ}
    (hn : j + 3 ≤ n) :
    incRun life j m k (ω.take n) = decode life m k (ω 0) (ω 1) (tapeVal j ω) (ω (j + 2))
```

```lean
/-- Coin, auxiliary, index, bridge number, read off a window. -/
def unpack (j : ℕ) (w : Fin (j + 3) → Bool) : Bool × Bool × Bool × Fin (2 ^ j) :=
  (w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨j + 2, by omega⟩,
    finFunctionFinEquiv fun t : Fin j => (⟨(w ⟨t + 2, by omega⟩).toNat, Bool.toNat_lt _⟩ : Fin 2))
```

```lean
theorem unpack_window (j : ℕ) (ω : Tape) :
    (unpack j (window (j + 3) ω)).1 = ω 0 ∧ (unpack j (window (j + 3) ω)).2.1 = ω 1 ∧
      (unpack j (window (j + 3) ω)).2.2.1 = ω (j + 2) ∧
      ((unpack j (window (j + 3) ω)).2.2.2 : ℕ) = tapeVal j ω
```

```lean
theorem unpack_bijective (j : ℕ) : Function.Bijective (unpack j)
```

```lean
/-- What a window must contain for the machine's output to begin with `h`. -/
def winPred (life : Bool → Bool → List Obs) (j m k : ℕ) (h : List Obs)
    (w : Fin (j + 3) → Bool) : Prop :=
  h <+: decode life m k (unpack j w).1 (unpack j w).2.1 (unpack j w).2.2.2 (unpack j w).2.2.1
```

```lean
theorem produces_eq (life : Bool → Bool → List Obs) (j m k : ℕ) {h : List Obs}
    (hh : h ≠ []) :
    Produces (incubatorWith life j m k) h = {ω | winPred life j m k h (window (j + 3) ω)}
```

```lean
/-- Summing over the `2 ^ j` bridge numbers: `m` of them pick the slot bridge, `k` the census
bridge, the rest output nothing. -/
theorem sum_bridge (life : Bool → Bool → List Obs) (m k N : ℕ) (hmk : m + k ≤ N)
    (c s i : Bool) {h : List Obs} (hh : h ≠ []) (q : ℝ≥0∞) :
    ∑ y : Fin N, (if h <+: decode life m k c s y i then q else 0) =
      m * (if h <+: slotOut life c s i then q else 0) +
        k * (if h <+: censusOut life c s i then q else 0)
```

```lean
/-- `M` of an incubator machine, for any nonempty history: each (coin, auxiliary, index)
triple has weight `2⁻¹ ^ 3`, the slot bridge `m / 2 ^ j`, the census bridge `k / 2 ^ j`. -/
theorem M_eq_sum (life : Bool → Bool → List Obs) (j m k : ℕ) (hmk : m + k ≤ 2 ^ j)
    {h : List Obs} (hh : h ≠ []) :
    M (incubatorWith life j m k) h = ∑ c : Bool, ∑ s : Bool, ∑ i : Bool,
      ((m : ℝ≥0∞) * (if h <+: slotOut life c s i then 2⁻¹ ^ (j + 3) else 0) +
        k * (if h <+: censusOut life c s i then 2⁻¹ ^ (j + 3) else 0))
```

```lean
/-- **The incubator machine** (Stuart's Figure 1 stream: wake, room label, coin reveal). -/
def incubator (j m k : ℕ) : MonoMachine Obs := incubatorWith lateReveal j m k
```

```lean
/-- The same experiment with the coin revealed before the room label. -/
def incubatorEarly (j m k : ℕ) : MonoMachine Obs := incubatorWith earlyReveal j m k
```

```lean
theorem M_wake_labelA_heads :
    M (incubator j m k) [wake, labelA, heads] = (m + 2 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_wake_labelA :
    M (incubator j m k) [wake, labelA] = (3 * m + 4 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_wake_labelB_heads :
    M (incubator j m k) [wake, labelB, heads] = (m + 2 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_wake_labelB :
    M (incubator j m k) [wake, labelB] = (3 * m + 4 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_wake :
    M (incubator j m k) [wake] = (6 * m + 8 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_early_wake_heads :
    M (incubatorEarly j m k) [wake, heads] = (2 * m + 4 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem M_early_wake :
    M (incubatorEarly j m k) [wake] = (6 * m + 8 * k) * 2⁻¹ ^ (j + 3)
```

```lean
theorem scale_ne_zero (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (j + 3) ≠ 0
```

```lean
theorem scale_ne_top (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (j + 3) ≠ ⊤
```

```lean
/-- The dyadic weights: `(a + 2c)/(3a + 4c)` with `a = m/2^j`, `c = k/2^j` is
`(m + 2k)/(3m + 4k)`. -/
theorem weights_div (j m k : ℕ) :
    ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) =
      ((m : ℝ≥0∞) + 2 * k) / (3 * m + 4 * k)
```

```lean
/-- **After the label.** The `A`-observer's prediction that the coin is revealed heads is
`(a + 2c)/(3a + 4c)`, `a = m/2^j` the slot weight and `c = k/2^j` the census weight. -/
theorem cond_labelA_heads :
    cond (incubator j m k) [wake, labelA] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j))
```

```lean
/-- The same for the `B`-observer. -/
theorem cond_labelB_heads :
    cond (incubator j m k) [wake, labelB] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j))
```

```lean
/-- **Before the label** (Stuart's §1.8), on the label-first stream: the total weight of the
heads continuations of `[wake]`, whichever label comes next, over `M [wake]`. -/
theorem preLabel_heads :
    (M (incubator j m k) [wake, labelA, heads] + M (incubator j m k) [wake, labelB, heads]) /
        M (incubator j m k) [wake] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j))
```

```lean
/-- On the label-first stream the symbol after `wake` is always a label, so the literal
`cond … [wake] [heads]` is `0`; the pre-label question is `preLabel_heads` there, or
`cond_early_heads` on the reveal-first stream. -/
theorem cond_wake_heads_late :
    cond (incubator j m k) [wake] [heads] = 0
```

```lean
/-- **Before the label, as a literal `cond`** (Stuart's §1.8): when the coin is revealed before
the room label, `cond … [wake] [heads]` is the same number as after the label. -/
theorem cond_early_heads :
    cond (incubatorEarly j m k) [wake] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j))
```

```lean
/-- Pure slot bridge (`k = 0`): thirder. -/
theorem cond_slot (j m : ℕ) (hm : 0 < m) (hmj : m ≤ 2 ^ j) :
    cond (incubator j m 0) [wake, labelA] [heads] = 3⁻¹
```

```lean
/-- Pure census bridge (`m = 0`): halfer. -/
theorem cond_census (j k : ℕ) (hk : 0 < k) (hkj : k ≤ 2 ^ j) :
    cond (incubator j 0 k) [wake, labelA] [heads] = 2⁻¹
```

```lean
/-- **The toy model's number, from a real semimeasure.** The incubator machine's prediction is
`SOA.labelPost (mix a c slot census)` of `SOA.lean`, with `a = m/2^j`, `c = k/2^j`. -/
theorem cond_eq_labelPost (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    cond (incubator j m k) [wake, labelA] [heads] =
      ENNReal.ofReal (labelPost (mix ((m : ℚ) / 2 ^ j) ((k : ℚ) / 2 ^ j) slot census) : ℝ)
```

```lean
theorem M_wake_labelA_ne_zero (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    M (incubator j m k) [wake, labelA] ≠ 0
```

```lean
/-- **Corollary.** For every universal `U` and all dyadic weights `a = m/2^j`, `c = k/2^j`
(`0 < m + k ≤ 2^j`), the machines `switch n U (incubator j m k)` are universal and their
post-label prediction of heads tends to `(a + 2c)/(3a + 4c)`. -/
theorem universal_incubator {U : MonoMachine Obs} (hU : Universal U) (j m k : ℕ)
    (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    (∀ n, Universal (switch n U (incubator j m k))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator j m k)) [wake, labelA] [heads])
        Filter.atTop
        (nhds (((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
          (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j))))
```

```lean
/-- In particular, from any universal machine: universal machines whose `A`-observer
prediction tends to the thirder `1/3`, and others whose prediction tends to the halfer `1/2`. -/
theorem universal_thirder_and_halfer {U : MonoMachine Obs} (hU : Universal U) :
    (∀ n, Universal (switch n U (incubator 0 1 0))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator 0 1 0)) [wake, labelA] [heads])
        Filter.atTop (nhds 3⁻¹) ∧
    (∀ n, Universal (switch n U (incubator 0 0 1))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator 0 0 1)) [wake, labelA] [heads])
        Filter.atTop (nhds 2⁻¹)
```
