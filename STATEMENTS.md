# Theorem and definition statements

Auto-extracted from the Lean sources (proofs omitted) for review of the *statements*. Deprecated aliases are omitted.


## `SOA.lean`


## `SOA/ContentAddressed.lean`

```lean
class `R` is SSA(`R`) for every history.
* `post_predCensus`: a **predicate census** ("pick uniformly among observers whose stream
  satisfies `φ`") is SSA with reference class `select P φ`; `post_censusTarget` is the case
  `φ = startsWith g`: SSA over the observers whose history begins with `g`. This prefix
  reading is *not* Armstrong's rule ("the agents you could be / could have been", which
  includes the post-anthropic copy who does not share your history): read literally after the
  label it gives `1/3` (`lateBeauty_full`), and for §1.8 its only both-copy target is the null
  history, diluted by bystanders (`early_null`). Matching the other copy after the divergence
  needs a non-prefix, label-blind test (`restIsShared`, `Test.rest`).
* `post_predHalt`, `post_haltTarget`: the **halting** version ("name an observer, output it if
  its stream satisfies `φ`, else halt") is SIA, for every history whose continuations satisfy `φ`.
* `post_firstTarget_self`: "output the first observer with history `g`" is existential
  (non-indexical) conditioning at `h = g`.
* `post_censusMix`: under a mixture of census bridges with program weights `a i`, bridge `i`
  enters with weight `a i * evi …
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
/-- A census over a content target `g` is SSA over the observers whose history begins with
`g`. -/
theorem post_censusTarget (μ : Measure W) (P : Population W O α) (g h : List α) (E : Set W) :
    post μ P (censusTarget P g) h E = ssaPost μ P (matching P g) h E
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
  /-- An episode of a life (canals, the American Revolution, …), indexed by `k`. -/
  | scene (k : ℕ)
  deriving DecidableEq
```

```lean
/-- `Signal` as `Fin 5 ⊕ ℕ`. -/
def Signal.equivSum : Signal ≃ Fin 5 ⊕ ℕ where
  toFun
    | .validate => .inl 0
    | .room true => .inl 1
    | .room false => .inl 2
    | .told => .inl 3
    | .elsewhere => .inl 4
    | .scene k => .inr k
  invFun
    | .inl 0 => .validate
    | .inl 1 => .room true
    | .inl 2 => .room false
    | .inl 3 => .told
    | .inl 4 => .elsewhere
    | .inr k => .scene k
  left_inv x := by
    rcases x with _ | ⟨_ | _⟩ | _ | _ | _ <;> rfl
  right_inv x := by
    rcases x with i | k
    · fin_cases i <;> rfl
    · rfl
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
/-- Figure 3, early-label Beauty: the room label first, then the validation history, which is
the same for both copies. -/
def earlyLife (r : Bool) : List Signal := [Signal.room r, Signal.validate]
```

```lean
/-- The scene that fills the Amsterdam (`true`) or Boston (`false`) childhood. -/
def childhood (r : Bool) : Signal := Signal.scene (if r then 0 else 1)
```

```lean
/-- The untold Sailor's child: city of birth, then a childhood whose content differs between
the two cities, then validation. No label-blind test matches both lives
(`sailor_rest_not_pair`). -/
def sailorLife (r : Bool) : List Signal := [Signal.room r, childhood r, Signal.validate]
```

```lean
/-- The told Sailor's child: as `sailorLife`, but told "your father is sailor #ID" before
validating. The two lives still differ in content. -/
def toldLife (r : Bool) : List Signal := [Signal.room r, childhood r, Signal.told, Signal.validate]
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
/-- Early-label Beauty, target = the null history before the divergence,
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
/-- **Order invariance at equal prices.** Late-label Beauty has the tests {shared pre-label
prefix, full `A` history, full `B` history}; early-label Beauty has {label-blind "the rest is
the shared content", full `A`, full `B`}. Both have one test matching the two copies and two
matching one copy each, so if the pair test is priced like the shared prefix the posteriors
agree. That pricing assumption is Armstrong's §1.8 condition 4 (a cheap test matching `h_A`
and `f h_A`); `earlyBeauty_priced` derives the price comparison from `KU`. -/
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
/-- (H3) Mixture of the single test `[room A]` (weight `a`) and the "told" predicate
(weight `c`): `(a + c)/(3a + 2c)`. -/
theorem told_mix (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith [Signal.room true]),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c)
```

```lean
/-- The same with the single test = the child's whole history. -/
theorem told_mix_full (a c : ℝ≥0∞) :
    post prior (population n toldLife)
      (censusMix ![a, c] ![select (population n toldLife) (startsWith (toldLife true)),
        select (population n toldLife) toldPred])
      (toldLife true) headsEv = (a + c) / (3 * a + 2 * c)
```

```lean
/-- The label-blind test "after the first symbol, my stream is `c`". For early-label Beauty
with `c = [validate]` it matches both copies (it is `restIsShared`); for the Sailor's children
it matches only one. -/
def restIs (c : List Signal) (s : List Signal) : Bool := decide (s.tail = c)
```

```lean
theorem restIs_validate : restIs [Signal.validate] = restIsShared := rfl
```

```lean
/-- **No label-blind rest test matches both untold children**: their lives differ after the
first symbol. -/
theorem sailor_rest_not_pair (c : List Signal) :
    ¬ (restIs c (sailorLife true) = true ∧ restIs c (sailorLife false) = true)
```

```lean
/-- The untold child's own-rest test matches only the child: **thirder**. -/
theorem sailor_rest :
    post prior (population n sailorLife)
      (predCensus (population n sailorLife) (restIs (sailorLife true).tail))
      (sailorLife true) headsEv = 3⁻¹
```

```lean
/-- The null target (before the divergence, shared with the bystanders). -/
theorem sailor_null :
    post prior (population n sailorLife) (censusTarget (population n sailorLife) [])
      (sailorLife true) headsEv = ((n : ℝ≥0∞) + 2) / (3 * n + 4)
```

```lean
/-- Single test (weight `a`, the child's own history) plus any test `φ` that matches both
children's lives and no bystander (weight `b`): `(a + b)/(3a + 2b)`. -/
theorem sailor_pair_mix (φ : List Signal → Bool) (hA : φ (sailorLife true) = true)
    (hB : φ (sailorLife false) = true) (hX : φ [Signal.elsewhere] = false) (a b : ℝ≥0∞) :
    post prior (population n sailorLife)
      (censusMix ![a, b] ![select (population n sailorLife) (startsWith (sailorLife true)),
        select (population n sailorLife) φ])
      (sailorLife true) headsEv = (a + b) / (3 * a + 2 * b)
```

```lean
/-- Codes for tests. -/
abbrev Test := List Signal ⊕ List Signal ⊕ (List Signal × List Signal) ⊕ Unit
```

```lean
/-- "The stream begins with `g`". -/
def Test.start (g : List Signal) : Test := .inl g
```

```lean
/-- "After the first symbol the stream is `c`" (label-blind). -/
def Test.rest (c : List Signal) : Test := .inr (.inl c)
```

```lean
/-- "The stream begins with `g` or with `g'`". -/
def Test.both (g g' : List Signal) : Test := .inr (.inr (.inl (g, g')))
```

```lean
/-- "I have been told who my father is". -/
def Test.told : Test := .inr (.inr (.inr ()))
```

```lean
/-- What a test code means. -/
def Test.eval : Test → List Signal → Bool
  | .inl g, s => startsWith g s
  | .inr (.inl c), s => restIs c s
  | .inr (.inr (.inl (g, g'))), s => startsWith g s || startsWith g' s
  | .inr (.inr (.inr _)), s => toldPred s
```

```lean
/-- Drop the label from a prefix test: `start (x :: c) ↦ rest c`. -/
def Test.dropLabel : Test → Test
  | .inl g => Test.rest g.tail
  | t => t
```

```lean
theorem Test.computable_dropLabel : Computable Test.dropLabel
```

```lean
/-- Program weight of the census bridge on test `t`. -/
noncomputable def testWeight (U : SOA.Solomonoff.MonoMachine Test) (t : Test) : ℝ≥0∞ :=
  SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU U t)
```

```lean
theorem twoPowNeg_add_nat (k : ℕ∞) (c : ℕ) :
    SOA.Solomonoff.twoPowNeg (k + c) = 2⁻¹ ^ c * SOA.Solomonoff.twoPowNeg k
```

```lean
/-- **The label-blind test costs at most a constant more than the labelled one**, with one
constant `c` for all contents `g` (`Universal.KU_map_le` applied to `Test.dropLabel`). -/
theorem testWeight_rest_ge {U : SOA.Solomonoff.MonoMachine Test}
    (hU : SOA.Solomonoff.Universal U) :
    ∃ c : ℕ, ∀ g : List Signal, 2⁻¹ ^ c * testWeight U (Test.start g) ≤
      testWeight U (Test.rest g.tail)
```

```lean
theorem testWeight_pos {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (t : Test) : testWeight U t ≠ 0
```

```lean
theorem testWeight_ne_top (U : SOA.Solomonoff.MonoMachine Test) (t : Test) :
    testWeight U t ≠ ⊤
```

```lean
/-- **Kraft**: for every `ε > 0` only finitely many tests have weight at least `ε`. Hence any
fixed test is heavier than all but finitely many single-history tests. This is the heuristic
behind `told_priced`'s hypothesis; it is not applied to a family of lives in this file. -/
theorem testWeight_finite (U : SOA.Solomonoff.MonoMachine Test) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    {t | ε ≤ testWeight U t}.Finite
```

```lean
/-- `(1+δ)/(3+2δ) ≤ (a+b)/(3a+2b)` when `δ a ≤ b`. -/
theorem mix_ge_of_le (a b δ : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) (hbt : b ≠ ⊤) (hδt : δ ≠ ⊤)
    (h : δ * a ≤ b) : (1 + δ) / (3 + 2 * δ) ≤ (a + b) / (3 * a + 2 * b)
```

```lean
/-- `(a+b)/(3a+2b) ≤ (1+ε)/(3+2ε)` when `b ≤ ε a`. -/
theorem mix_le_of_le (a b ε : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) (hεt : ε ≠ ⊤)
    (h : b ≤ ε * a) : (a + b) / (3 * a + 2 * b) ≤ (1 + ε) / (3 + 2 * ε)
```

```lean
/-- **Early-label Beauty, relative to the full-history single test.** In the mixture of the
label-blind pair test and the *full-history* single test, both weighted by `2^{-KU}`, the answer
is at least `(1 + 2^{-c})/(3 + 2·2^{-c})`, `c` depending only on `U`. The bound is relative to
that single test: the cheap label test `start [room A]` also matches only the `A`-copy, and
with it included the answer tends to `1/3` for complex content (`earlyC_thirder`). -/
theorem earlyBeauty_priced : ∃ c : ℕ, ∀ wB : ℝ≥0∞,
    (1 + 2⁻¹ ^ c) / (3 + 2 * 2⁻¹ ^ c) ≤
      post prior (population n earlyLife)
        (earlyTargets n (testWeight U (Test.rest [Signal.validate]))
          (testWeight U (Test.start (earlyLife true))) wB) (earlyLife true) headsEv
```

```lean
/-- **Told Sailor's child, priced by complexity.** The token test `Test.told` has a fixed
weight. Whenever the single-history test weighs at most `δ⁻¹` times it, the answer is at least
`(1 + δ)/(3 + 2δ)`. The weight comparison is a hypothesis (see `testWeight_finite` for why it
is expected for long lives). -/
theorem told_priced (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (h : δ * testWeight U (Test.start (toldLife true)) ≤ testWeight U Test.told) :
    (1 + δ) / (3 + 2 * δ) ≤
      post prior (population n toldLife)
        (censusMix ![testWeight U (Test.start (toldLife true)), testWeight U Test.told]
          ![select (population n toldLife) (startsWith (toldLife true)),
            select (population n toldLife) toldPred]) (toldLife true) headsEv
```

```lean
/-- **Untold Sailor's child, priced by complexity, under the one hypothesis that separates
it from the told child**: every test matching both lives costs at least `log₂(1/ε)` bits more
than the child's own history (`hpair`). That is a *lower* bound on complexity, which
`SOA.Solomonoff.Complexity` does not provide; it is the claim that the cheapest description
of the pair must encode both lives. Under it the answer is at most `(1 + ε)/(3 + 2ε)`. -/
theorem untold_priced (ε : ℝ≥0∞) (hε : ε ≠ ⊤) (t : Test)
    (hA : t.eval (sailorLife true) = true) (hB : t.eval (sailorLife false) = true)
    (hX : t.eval [Signal.elsewhere] = false)
    (hpair : testWeight U t ≤ ε * testWeight U (Test.start (sailorLife true))) :
    post prior (population n sailorLife)
      (censusMix ![testWeight U (Test.start (sailorLife true)), testWeight U t]
        ![select (population n sailorLife) (startsWith (sailorLife true)),
          select (population n sailorLife) t.eval]) (sailorLife true) headsEv ≤
      (1 + ε) / (3 + 2 * ε)
```

```lean
/-- **Two tests, general form.** A single test `φ₁` matching only the `A`-life and a pair test
`φ₂` matching both lives (neither matching a bystander), weights `a`, `b`:
`P(H | life true) = (a + b)/(3a + 2b)`. -/
theorem post_two_tests (n : ℕ) (life : Bool → List Signal) (φ₁ φ₂ : List Signal → Bool)
    (h1A : φ₁ (life true) = true) (h1B : φ₁ (life false) = false)
    (h1X : φ₁ [Signal.elsewhere] = false) (h2A : φ₂ (life true) = true)
    (h2B : φ₂ (life false) = true) (h2X : φ₂ [Signal.elsewhere] = false)
    (hpB : startsWith (life true) (life false) = false)
    (hpX : startsWith (life true) [Signal.elsewhere] = false) (a b : ℝ≥0∞) :
    post prior (population n life)
      (censusMix ![a, b] ![select (population n life) φ₁, select (population n life) φ₂])
      (life true) headsEv = (a + b) / (3 * a + 2 * b)
```

```lean
/-- Early-label Beauty with shared content `c`: the label, then `c`. -/
def earlyC (c : List Signal) (r : Bool) : List Signal := Signal.room r :: c
```

```lean
/-- **Early label, with the cheap label test.** Adding the single test `start [room A]`
(weight `W`) to the label-blind pair test `rest c` (weight `b`): `(W + b)/(3W + 2b)`. -/
theorem earlyC_mix (n : ℕ) (c : List Signal) (hc : c ≠ []) (W b : ℝ≥0∞) :
    post prior (population n (earlyC c))
      (censusMix ![W, b] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.rest c).eval]) (earlyC c true) headsEv =
      (W + b) / (3 * W + 2 * b)
```

```lean
/-- **Early-label Beauty tends to the thirder answer for complex content.** For every `δ > 0`,
all but finitely many shared contents give `P(H | h_A) ≤ (1 + δ)/(3 + 2δ)` (which tends to `1/3`
as `δ → 0`), because the label test `start [room A]` has fixed weight while, by Kraft, the pair
test `rest c` is light for all but finitely many `c`. -/
theorem earlyC_thirder {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (n : ℕ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδt : δ ≠ ⊤) :
    {c : List Signal | c ≠ [] ∧ (1 + δ) / (3 + 2 * δ) <
      post prior (population n (earlyC c))
        (censusMix ![testWeight U (Test.start [Signal.room true]), testWeight U (Test.rest c)]
          ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
            select (population n (earlyC c)) (Test.rest c).eval])
          (earlyC c true) headsEv}.Finite
```

```lean
/-- Late-label Beauty with shared content `validate :: d`: the content, then the label. -/
def lateC (d : List Signal) (r : Bool) : List Signal := Signal.validate :: d ++ [Signal.room r]
```

```lean
/-- The contents a test could single out. -/
def Test.candidates : Test → List (List Signal)
  | .inl g => [g.dropLast.tail]
  | .inr (.inl e) => [e.dropLast]
  | .inr (.inr (.inl (g, g'))) => [g.dropLast.tail, g'.dropLast.tail]
  | .inr (.inr (.inr _)) => []
```

```lean
theorem eq_of_prefix_concat {g L : List Signal} {x y : Signal}
    (h1 : g <+: L ++ [x]) (h2 : ¬ g <+: L ++ [y]) : g = L ++ [x]
```

```lean
/-- **Every test in our language that matches exactly one late-label copy encodes the
content**: `d` is among the test's candidates. (The told token matches both or neither.) -/
theorem lateC_single_determines (d : List Signal) (t : Test)
    (hA : t.eval (lateC d true) = true) (hB : t.eval (lateC d false) = false) :
    d ∈ t.candidates
```

```lean
/-- **Late label: single-copy tests are as light as the content is complex.** For `ε > 0`, only
finitely many contents `d` have a test of weight `≥ ε` that matches exactly one late copy. -/
theorem lateC_single_finite (U : SOA.Solomonoff.MonoMachine Test) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    {d : List Signal | ∃ t : Test, t.eval (lateC d true) = true ∧
      t.eval (lateC d false) = false ∧ ε ≤ testWeight U t}.Finite
```

```lean
/-- **Late label: the pair test costs at most a constant more than the content.**
`start (validate :: d)` is a computable function of `d`. -/
theorem lateC_pair_ge {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    (V : SOA.Solomonoff.MonoMachine (List Signal)) :
    ∃ c : ℕ, ∀ d, 2⁻¹ ^ c * SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU V d) ≤
      testWeight U (Test.start (Signal.validate :: d))
```

```lean
/-- Read the content off a prefix or rest test. -/
def Test.decode : Test → List Signal
  | .inl g => g.reverse.tail.reverse.tail
  | .inr (.inl e) => e.reverse.tail.reverse
  | _ => []
```

```lean
theorem Test.computable_decode : Computable Test.decode
```

```lean
/-- **Late label: the full-history single test is no heavier than the content, up to a
constant.** -/
theorem lateC_single_le (V : SOA.Solomonoff.MonoMachine (List Signal))
    (hV : SOA.Solomonoff.Universal V) (U : SOA.Solomonoff.MonoMachine Test) :
    ∃ c : ℕ, ∀ d, 2⁻¹ ^ c * testWeight U (Test.start (lateC d true)) ≤
      SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.KU V d)
```

```lean
/-- **Late-label Beauty stays away from the thirder answer, uniformly in the content.** With
the shared-prefix pair test and the full-history single test priced by `KU`, there is a
constant `c` (depending only on the machines) with `(1 + 2^{-c})/(3 + 2·2^{-c}) ≤ P(H | h_A)`
for every content. Contrast `earlyC_thirder`. -/
theorem lateC_priced {U : SOA.Solomonoff.MonoMachine Test} (hU : SOA.Solomonoff.Universal U)
    {V : SOA.Solomonoff.MonoMachine (List Signal)} (hV : SOA.Solomonoff.Universal V) (n : ℕ) :
    ∃ c : ℕ, ∀ d : List Signal, (1 + 2⁻¹ ^ c) / (3 + 2 * 2⁻¹ ^ c) ≤
      post prior (population n (lateC d))
        (censusMix ![testWeight U (Test.start (lateC d true)),
            testWeight U (Test.start (Signal.validate :: d))]
          ![select (population n (lateC d)) (Test.start (lateC d true)).eval,
            select (population n (lateC d)) (Test.start (Signal.validate :: d)).eval])
        (lateC d true) headsEv
```

```lean
/-- The four-world Beauty population without bystanders, ordered rooms. -/
def beauty0 : Population World Bool Signal :=
  ⟨fun w r => aliveIn 0 w (.inl r), fun _ r => lateLife r⟩
```

```lean
def lastIsA (s : List Signal) : Bool := decide (s.getLast? = some (Signal.room true))
```

```lean
theorem late_lastIsA_mix (n : ℕ) (d : List Signal) (W b : ℝ≥0∞) :
    post prior (population n (lateC d))
      (censusMix ![W, b] ![select (population n (lateC d)) lastIsA,
        select (population n (lateC d)) (startsWith (Signal.validate :: d))])
      (lateC d true) headsEv = (W + b) / (3 * W + 2 * b)
```

```lean
theorem early_both_mix (n : ℕ) (c : List Signal) (W W' : ℝ≥0∞) :
    post prior (population n (earlyC c))
      (censusMix ![W, W'] ![select (population n (earlyC c)) (Test.start [Signal.room true]).eval,
        select (population n (earlyC c)) (Test.both [Signal.room true] [Signal.room false]).eval])
      (earlyC c true) headsEv = (W + W') / (3 * W + 2 * W')
```


## `SOA/Decision.lean`

```lean
class `R`):
```

```lean
/-- The egoistic expected payoff: the expectation of a world-dependent payoff `f` (what this
copy receives in world `w`) under the posterior of bridge `b` given the history `h`. -/
noncomputable def postExpect (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ w, (∑ o, b.sel w o * K o h) * f w ∂μ) / joint μ b K h Set.univ
```

```lean
/-- `postExpect` is the expectation for `post`: on an indicator it is the posterior probability. -/
theorem postExpect_indicator_one (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {E : Set W} (hE : MeasurableSet E) :
    postExpect μ b K h (E.indicator 1) = post μ b K h E
```

```lean
/-- World-prior value of the payoff `f` summed over copies, copy `o` in world `w` weighted by
the bridge weight `b.sel w o`. -/
noncomputable def careValue (μ : Measure W) (b : Bridge W O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, (∑ o, b.sel w o) * f w ∂μ
```

```lean
/-- **Total utility**: the world-prior expectation of the payoff summed over the existing
copies `R w`. -/
noncomputable def totalValue (μ : Measure W) (R : W → Finset O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∑ _o ∈ R w, f w ∂μ
```

```lean
/-- **Average utility**: the world-prior expectation of the mean payoff over the existing
copies `R w` (worlds with no copy contribute `0`). -/
noncomputable def averageValue (μ : Measure W) (R : W → Finset O) (f : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ((R w).card : ℝ≥0∞)⁻¹ * ∑ _o ∈ R w, f w ∂μ
```

```lean
/-- **The bridge is a weighting of copies.** For a history `h` that every candidate observer
shares (each copy is in the same situation, so their decisions are linked), the egoistic
expected payoff under any bridge is the world-prior value of the payoff summed over copies
with the bridge weights, normalised. -/
theorem postExpect_of_shared (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞) (f : W → ℝ≥0∞) :
    postExpect μ b K h f = careValue μ b f / careValue μ b 1
```

```lean
/-- The fixed-address bridge weights every existing copy by `c`: its copy-weighted value is `c`
times the total value. -/
theorem careValue_addressBridge [DecidableEq O] (μ : Measure W) (R : W → Finset O) {c : ℝ≥0∞}
    (hc : c ≠ ∞)
    (f : W → ℝ≥0∞) :
    careValue μ (addressBridge (fun w o => o ∈ R w) c) f = c * totalValue μ R f
```

```lean
/-- The census bridge weights each existing copy by `1/|R w|`: its copy-weighted value is the
average value. -/
theorem careValue_censusBridge [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    (f : W → ℝ≥0∞) :
    careValue μ (censusBridge R) f = averageValue μ R f
```

```lean
/-- **SIA egoist = total utilitarian (expectations).** -/
theorem postExpect_addressBridge_of_shared [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (f : W → ℝ≥0∞) :
    postExpect μ (addressBridge (fun w o => o ∈ R w) c) K h f =
      totalValue μ R f / totalValue μ R 1
```

```lean
/-- **SSA egoist = average utilitarian (expectations).** -/
theorem postExpect_censusBridge_of_shared [DecidableEq O] (μ : Measure W) (R : W → Finset O)
    (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (f : W → ℝ≥0∞) :
    postExpect μ (censusBridge R) K h f = averageValue μ R f / averageValue μ R 1
```

```lean
/-- A bet offered to every existing copy: if it accepts, a copy in world `w` receives `gain w`
and pays `loss w`. Every copy is offered the same bet. -/
structure Bet (W : Type*) where
  /-- What an accepting copy receives in world `w`. -/
  gain : W → ℝ≥0∞
  /-- What an accepting copy pays in world `w`. -/
  loss : W → ℝ≥0∞
```

```lean
/-- The egoistic agent with bridge `b` and history `h` accepts: its expected gain exceeds its
expected loss under its own posterior. -/
def Bet.EgoAccepts (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (β : Bet W) : Prop :=
  postExpect μ b K h β.loss < postExpect μ b K h β.gain
```

```lean
/-- The world-prior agent that weights copies by `b` accepts. -/
def Bet.CareAccepts (μ : Measure W) (b : Bridge W O) (β : Bet W) : Prop :=
  careValue μ b β.loss < careValue μ b β.gain
```

```lean
/-- The total utilitarian accepts: accepting raises the expected total payoff of all copies. -/
def Bet.TotalAccepts (μ : Measure W) (R : W → Finset O) (β : Bet W) : Prop :=
  totalValue μ R β.loss < totalValue μ R β.gain
```

```lean
/-- The average utilitarian accepts: accepting raises the expected mean payoff of the copies. -/
def Bet.AverageAccepts (μ : Measure W) (R : W → Finset O) (β : Bet W) : Prop :=
  averageValue μ R β.loss < averageValue μ R β.gain
```

```lean
/-- **Every bridge egoist is a world-prior agent with a utility over copies**, the weights
being the bridge weights (shared history, linked decisions). -/
theorem egoAccepts_iff_of_shared (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (hZ0 : careValue μ b 1 ≠ 0) (hZt : careValue μ b 1 ≠ ∞) (β : Bet W) :
    β.EgoAccepts μ b K h ↔ β.CareAccepts μ b
```

```lean
/-- **SIA egoist ≡ total utilitarian.** With a history every candidate shares, the
fixed-address agent accepts exactly the bets that raise the expected total payoff. The side
condition: the expected number of copies `totalValue μ R 1` is positive and finite. -/
theorem egoAccepts_addressBridge_iff_of_shared [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (h : H)
    {k : ℝ≥0∞} (hK : ∀ o, K o h = k) (hk0 : k ≠ 0) (hkt : k ≠ ∞)
    (hN0 : totalValue μ R 1 ≠ 0) (hNt : totalValue μ R 1 ≠ ∞) (β : Bet W) :
    β.EgoAccepts μ (addressBridge (fun w o => o ∈ R w) c) K h ↔ β.TotalAccepts μ R
```

```lean
/-- **SSA egoist ≡ average utilitarian.** With a history every candidate shares, the census
agent accepts exactly the bets that raise the expected average payoff. The side condition:
`averageValue μ R 1`, the probability that some copy exists, is positive and finite. -/
theorem egoAccepts_censusBridge_iff_of_shared [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (K : O → H → ℝ≥0∞) (h : H) {k : ℝ≥0∞} (hK : ∀ o, K o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (hN0 : averageValue μ R 1 ≠ 0) (hNt : averageValue μ R 1 ≠ ∞)
    (β : Bet W) :
    β.EgoAccepts μ (censusBridge R) K h ↔ β.AverageAccepts μ R
```

```lean
/-- The egoistic expected payoff of the observer `o` from the bare fact "I am `o`". -/
noncomputable def labelExpect (μ : Measure W) (b : Bridge W O) (o : O) (f : W → ℝ≥0∞) :
    ℝ≥0∞ :=
  (∫⁻ w, b.sel w o * f w ∂μ) / ∫⁻ w, b.sel w o ∂μ
```

```lean
/-- For a history only `o` can have, the life history cancels from the expected payoff, as it
does from the posterior (`post_eq_labelPost_of_exclusive`). -/
theorem postExpect_eq_labelExpect_of_exclusive (μ : Measure W) (b : Bridge W O)
    (K : O → H → ℝ≥0∞) (o : O) (h : H) (hx : Exclusive K o h) (f : W → ℝ≥0∞) :
    postExpect μ b K h f = labelExpect μ b o f
```

```lean
/-- Summed over all candidate observers, the egoistic numerators are the copy-weighted value. -/
theorem sum_lintegral_sel_mul (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) {f : W → ℝ≥0∞} (hf : Measurable f) :
    ∑ o, ∫⁻ w, b.sel w o * f w ∂μ = careValue μ b f
```

```lean
/-- **Labelled egoist ≡ copy-weighted world-prior agent, for symmetric positions.** If the
bet looks the same from every candidate observer's position (`hsg`, `hsl`), the egoist who
knows it is `o` accepts exactly the bets the bridge-weighted world-prior agent accepts. -/
theorem egoAccepts_iff_of_exclusive_of_symmetric (μ : Measure W) (b : Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (o : O) (h : H)
    (hx : Exclusive K o h) (hZ0 : ∫⁻ w, b.sel w o ∂μ ≠ 0) (hZt : ∫⁻ w, b.sel w o ∂μ ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w, b.sel w o' * β.gain w ∂μ = ∫⁻ w, b.sel w o * β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w, b.sel w o' * β.loss w ∂μ = ∫⁻ w, b.sel w o * β.loss w ∂μ) :
    β.EgoAccepts μ b K h ↔ β.CareAccepts μ b
```

```lean
/-- The census bridge on a measurable reference class is measurable in the world. -/
theorem measurable_censusBridge_sel [DecidableEq O] (R : W → Finset O)
    (hR : ∀ o, MeasurableSet {w | o ∈ R w}) (o : O) :
    Measurable fun w => (censusBridge R).sel w o
```

```lean
/-- The fixed-address bridge on a measurable reference class is measurable in the world. -/
theorem measurable_addressBridge_sel [DecidableEq O] (R : W → Finset O)
    (hR : ∀ o, MeasurableSet {w | o ∈ R w})
    (c : ℝ≥0∞) (o : O) :
    Measurable fun w => (addressBridge (fun w o => o ∈ R w) c).sel w o
```

```lean
/-- **SIA egoist ≡ total utilitarian, after the label.** -/
theorem egoAccepts_addressBridge_iff_of_exclusive [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (hR : ∀ o, MeasurableSet {w | o ∈ R w}) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ∞) (K : O → H → ℝ≥0∞) (o : O) (h : H) (hx : Exclusive K o h)
    (hZ0 : μ {w | o ∈ R w} ≠ 0) (hZt : μ {w | o ∈ R w} ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w in {w | o' ∈ R w}, β.gain w ∂μ = ∫⁻ w in {w | o ∈ R w}, β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w in {w | o' ∈ R w}, β.loss w ∂μ = ∫⁻ w in {w | o ∈ R w}, β.loss w ∂μ) :
    β.EgoAccepts μ (addressBridge (fun w o => o ∈ R w) c) K h ↔ β.TotalAccepts μ R
```

```lean
/-- **SSA egoist ≡ average utilitarian, after the label.** -/
theorem egoAccepts_censusBridge_iff_of_exclusive [DecidableEq O] (μ : Measure W)
    (R : W → Finset O) (hR : ∀ o, MeasurableSet {w | o ∈ R w}) (K : O → H → ℝ≥0∞) (o : O)
    (h : H) (hx : Exclusive K o h) (hZ0 : ∫⁻ w, (censusBridge R).sel w o ∂μ ≠ 0)
    (hZt : ∫⁻ w, (censusBridge R).sel w o ∂μ ≠ ∞)
    (β : Bet W) (hg : Measurable β.gain) (hl : Measurable β.loss)
    (hsg : ∀ o', ∫⁻ w, (censusBridge R).sel w o' * β.gain w ∂μ =
      ∫⁻ w, (censusBridge R).sel w o * β.gain w ∂μ)
    (hsl : ∀ o', ∫⁻ w, (censusBridge R).sel w o' * β.loss w ∂μ =
      ∫⁻ w, (censusBridge R).sel w o * β.loss w ∂μ) :
    β.EgoAccepts μ (censusBridge R) K h ↔ β.AverageAccepts μ R
```

```lean
/-- The egoistic expected payoff of the coin bet `u` to an observer with history `h`, under
the posterior of bridge `b`. -/
def postEV (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) (u : Coin → ℚ) : ℚ :=
  (∑ w, weight b K h w * u w.coin) / likelihood b K h
```

```lean
/-- `postEV` is the expectation for `post`: the ticket paying `1` on heads is worth `post`. -/
theorem postEV_heads (b : Bridge) (K : Side → Hist → ℚ) (h : Hist) :
    postEV b K h (fun c => if c = .H then 1 else 0) = post b K h
```

```lean
/-- World-prior expectation of the **total** payoff of the bet, summed over the existing
copies (`1/4` per world). -/
def totalEV (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * ∑ _r ∈ occupants w, u w.coin
```

```lean
/-- World-prior expectation of the **average** payoff of the bet over the existing copies. -/
def averageEV (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * (((occupants w).card : ℚ)⁻¹ * ∑ _r ∈ occupants w, u w.coin)
```

```lean
theorem totalEV_eq (u : Coin → ℚ) : totalEV u = u .H / 2 + u .T
```

```lean
theorem averageEV_eq (u : Coin → ℚ) : averageEV u = (u .H + u .T) / 2
```

```lean
/-- **An egoist bets at its bridge's probability.** For any bridge and any history only the
`A`-observer can have (after the room label, or a whole Amsterdam childhood), the expected
payoff of every coin bet is `p · u H + (1 - p) · u T` with `p = labelPost b`. -/
theorem postEV_eq_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (u : Coin → ℚ) :
    postEV b K h u = labelPost b * u .H + (1 - labelPost b) * u .T
```

```lean
/-- **The same before the label**, for symmetric bridges: the observers share the history. -/
theorem postEV_eq_of_shared (b : Bridge) (hs : b.Symmetric) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0)
    (u : Coin → ℚ) :
    postEV b K h u = labelPost b * u .H + (1 - labelPost b) * u .T
```

```lean
/-- World-prior expectation of the payoff summed over existing copies, copy `r` in world `w`
weighted by the bridge weight `b.sel w r`. -/
def careEV (b : Bridge) (u : Coin → ℚ) : ℚ :=
  ∑ w : World, (1 / 4) * ∑ r ∈ occupants w, b.sel w r * u w.coin
```

```lean
/-- For a symmetric bridge, the copy-weighted world-prior agent bets at the bridge's
probability. -/
theorem careEV_div_careEV_one (b : Bridge) (hs : b.Symmetric)
    (hpos : sHA b + sTA b + sTB b ≠ 0) (u : Coin → ℚ) :
    careEV b u / careEV b 1 = labelPost b * u .H + (1 - labelPost b) * u .T
```

```lean
/-- **The utility that makes a symmetric bridge's probabilities the right betting odds** is the
bridge-weighted sum of payoffs over copies: the egoist with an `A`-only history decides
exactly as the world-prior agent maximising `careEV b`. -/
theorem postEV_eq_careEV_div_of_A_history (b : Bridge) (hs : b.Symmetric) (K : Side → Hist → ℚ)
    (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0)
    (u : Coin → ℚ) :
    postEV b K h u = careEV b u / careEV b 1
```

```lean
/-- The slot bridge weights every copy by `1/2`: its copy-weighted utility is half the total. -/
theorem careEV_slot (u : Coin → ℚ) : careEV slot u = totalEV u / 2
```

```lean
/-- The census bridge weights each copy by `1/(number of copies)`: its copy-weighted utility is
the average. -/
theorem careEV_census (u : Coin → ℚ) : careEV census u = averageEV u
```

```lean
theorem slot_sum_ne_zero : sHA slot + sTA slot + sTB slot ≠ 0
```

```lean
theorem census_sum_ne_zero : sHA census + sTA census + sTB census ≠ 0
```

```lean
/-- **Slot (SIA) egoist = total utilitarian**, after the label: the egoistic expected payoff
is `2/3` of the expected total payoff, for every coin bet. -/
theorem postEV_slot_of_A_history (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV slot K h u = 2 / 3 * totalEV u
```

```lean
/-- **Census (SSA) egoist = average utilitarian**, after the label: the egoistic expected
payoff is the expected average payoff, for every coin bet. -/
theorem postEV_census_of_A_history (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV census K h u = averageEV u
```

```lean
/-- Slot egoist = total utilitarian before the label. -/
theorem postEV_slot_of_shared (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV slot K h u = 2 / 3 * totalEV u
```

```lean
/-- Census egoist = average utilitarian before the label. -/
theorem postEV_census_of_shared (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV census K h u = averageEV u
```

```lean
/-- **Same preferences over bets**: the slot egoist prefers `v` to `u` exactly when `v` has the
larger expected total payoff. -/
theorem postEV_slot_lt_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0)
    (u v : Coin → ℚ) :
    postEV slot K h u < postEV slot K h v ↔ totalEV u < totalEV v
```

```lean
/-- The census egoist prefers `v` to `u` exactly when `v` has the larger expected average
payoff. -/
theorem postEV_census_lt_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u v : Coin → ℚ) :
    postEV census K h u < postEV census K h v ↔ averageEV u < averageEV v
```

```lean
/-- **Accepted bets coincide (slot / total).** Refusing pays `0`. -/
theorem zero_lt_postEV_slot_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    0 < postEV slot K h u ↔ 0 < totalEV u
```

```lean
/-- **Accepted bets coincide (census / average).** -/
theorem zero_lt_postEV_census_iff (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    0 < postEV census K h u ↔ 0 < averageEV u
```

```lean
/-- **`P_L` mixes the utilities.** Under the mixture of slot code (weight `a`) and census code
(weight `c`), the egoistic expected payoff is a positive multiple of `a·Total + 2c·Average`: the
mixture agent is a world-prior agent with that mixed utility. -/
theorem postEV_mix_slot_census_of_A_history (a c : ℚ) (hc : 0 ≤ c) (hac : 0 < a + c)
    (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) (u : Coin → ℚ) :
    postEV (mix a c slot census) K h u =
      2 * (a * totalEV u + 2 * c * averageEV u) / (3 * a + 4 * c)
```

```lean
/-- A ticket that pays `1` if the coin landed heads, bought at price `p`. -/
def ticket (p : ℚ) : Coin → ℚ
  | .H => 1 - p
  | .T => -p
```

```lean
theorem postEV_ticket_of_A_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (p : ℚ) :
    postEV b K h (ticket p) = labelPost b - p
```

```lean
/-- **An egoist bets at its probabilities** (Stuart's answer to Signer): it buys the heads
ticket exactly when the price is below its bridge's `P(H)`. -/
theorem zero_lt_postEV_ticket_iff (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hpos : sHA b + sTA b + sTB b ≠ 0) (p : ℚ) :
    0 < postEV b K h (ticket p) ↔ p < labelPost b
```

```lean
/-- The census egoist (Beauty) buys the heads ticket below `1/2` (odds `1:1`), the slot egoist
(the Sailor's child) below `1/3` (odds `1:2` on `H:T`). -/
theorem ticket_census_slot (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (p : ℚ) :
    (0 < postEV census K h (ticket p) ↔ p < 1 / 2) ∧
      (0 < postEV slot K h (ticket p) ↔ p < 1 / 3)
```

```lean
/-- The same break-even prices from the world-prior side: `1/3` for total, `1/2` for average
utility. -/
theorem ticket_total_average (p : ℚ) :
    (0 < totalEV (ticket p) ↔ p < 1 / 3) ∧ (0 < averageEV (ticket p) ↔ p < 1 / 2)
```

```lean
/-- Among all copies, over the world prior, the expected fraction that see heads is `1/3`:
the slot probability is a frequency over copies. -/
theorem totalEV_heads_div_totalEV_one :
    totalEV (fun c => if c = .H then 1 else 0) / totalEV 1 = 1 / 3
```

```lean
/-- Per world, the census probability is the heads frequency `1/2`. -/
theorem averageEV_heads_div_averageEV_one :
    averageEV (fun c => if c = .H then 1 else 0) / averageEV 1 = 1 / 2
```

```lean
/-- The bet "win `1` on heads, lose `3/4` on tails", offered to every copy. -/
def disputedBet : Coin → ℚ
  | .H => 1
  | .T => -(3 / 4)
```

```lean
/-- **Where the egoistic census agent and the total utilitarian part.** After the label, the
census egoist expects `+1/8` from `disputedBet` and accepts; summed over all copies the bet
loses `1/4` per experiment, so the total utilitarian refuses (and so does the slot egoist, who
expects `-1/6`). This is Signer's worry made exact: the halfer Beauties who all accept are,
together, losing money, while each one's expected share is positive because each world counts
once in the average. -/
theorem census_accepts_total_rejects (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) :
    postEV census K h disputedBet = 1 / 8 ∧ totalEV disputedBet = -(1 / 4) ∧
      postEV slot K h disputedBet = -(1 / 6) ∧ averageEV disputedBet = 1 / 8
```

```lean
/-- So the census egoist is *not* a total utilitarian: no `A`-history makes their accepted
bets agree. -/
theorem not_forall_census_iff_total (K : Side → Hist → ℚ) (h : Hist) (hB : K .B h = 0)
    (hA : K .A h ≠ 0) :
    ¬ ∀ u, (0 < postEV census K h u ↔ 0 < totalEV u)
```

```lean
/-- The room plaque: history `r'` ("the plaque reads `r'`") is had only by the observer at
`r'`. -/
noncomputable def plaque : Side → Side → ℝ≥0∞ := fun r r' => if r = r' then 1 else 0
```

```lean
theorem plaque_exclusive (r : Side) : General.Exclusive plaque r r
```

```lean
/-- A coin bet with nonnegative gain and loss, as a `General.Bet` on worlds. -/
def coinBet (g l : Coin → ℝ≥0∞) : General.Bet World := ⟨fun w => g w.coin, fun w => l w.coin⟩
```

```lean
theorem setLIntegral_occupants (g : Coin → ℝ≥0∞) (r : Side) :
    ∫⁻ w in {w | r ∈ occupants w}, g w.coin ∂prior = 4⁻¹ * (g .H + 2 * g .T)
```

```lean
theorem lintegral_censusBridge_occupants (g : Coin → ℝ≥0∞) (r : Side) :
    ∫⁻ w, (General.censusBridge occupants).sel w r * g w.coin ∂prior =
      4⁻¹ * (g .H + g .T)
```

```lean
theorem prior_A_occupied : prior {w | Side.A ∈ occupants w} = 4⁻¹ * 3
```

```lean
/-- **SIA egoist ≡ total utilitarian, in the incubator after the label**: the general theorem
`General.egoAccepts_addressBridge_iff_of_exclusive` applies to every coin bet. -/
theorem incubator_egoAccepts_address_iff (g l : Coin → ℝ≥0∞) :
    (coinBet g l).EgoAccepts prior (General.addressBridge (fun w r => r ∈ occupants w) 1)
        plaque .A ↔ (coinBet g l).TotalAccepts prior occupants
```

```lean
/-- **SSA egoist ≡ average utilitarian, in the incubator after the label.** -/
theorem incubator_egoAccepts_census_iff (g l : Coin → ℝ≥0∞) :
    (coinBet g l).EgoAccepts prior (General.censusBridge occupants) plaque .A ↔
      (coinBet g l).AverageAccepts prior occupants
```

```lean
/-- `disputedBet` scaled by `4`: win `4` on heads, lose `3` on tails. -/
def disputedGain : Coin → ℝ≥0∞
  | .H => 4
  | .T => 0
```

```lean
/-- `disputedBet` scaled by `4`: what is paid. -/
def disputedLoss : Coin → ℝ≥0∞
  | .H => 0
  | .T => 3
```

```lean
/-- **The disagreement in `SOA.General`'s own terms**: the labelled census egoist accepts the
bet, the labelled address (SIA) egoist refuses it, and these are exactly the average and the
total utilitarian's verdicts. -/
theorem incubator_census_accepts_address_rejects :
    (coinBet disputedGain disputedLoss).EgoAccepts prior (General.censusBridge occupants)
        plaque .A ∧
      (coinBet disputedGain disputedLoss).AverageAccepts prior occupants ∧
      ¬ (coinBet disputedGain disputedLoss).EgoAccepts prior
        (General.addressBridge (fun w r => r ∈ occupants w) 1) plaque .A ∧
      ¬ (coinBet disputedGain disputedLoss).TotalAccepts prior occupants
```


## `SOA/FNC.lean`

```lean
/-- The probability that at least one of `n` observers, each matching independently with
probability `p`, matches: `1 - (1 - p)^n`. -/
noncomputable def matchProb (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := 1 - (1 - p) ^ n
```

```lean
theorem pow_add_mul_geom {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n + p * ∑ k ∈ range n, (1 - p) ^ k = 1
```

```lean
/-- `1 - (1 - p)^n = p · Σ_{k<n} (1 - p)^k`. -/
theorem matchProb_eq_mul {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    matchProb p n = p * ∑ k ∈ range n, (1 - p) ^ k
```

```lean
theorem matchProb_zero_right (p : ℝ≥0∞) : matchProb p 0 = 0
```

```lean
theorem matchProb_one_right {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 1 = p
```

```lean
theorem matchProb_one_left (n : ℕ) : matchProb 1 n = if n = 0 then 0 else 1
```

```lean
theorem measurableSet_coord [MeasurableSpace D] [MeasurableSingletonClass D] (o : O) (x : D) :
    MeasurableSet {d : O → D | d o = x}
```

```lean
/-- **The chance that somebody among `S` has exactly my detailed experience `x`**, when every
observer's detail is drawn independently from `ν`. -/
theorem pi_someMatch [Fintype O] [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (S : Finset O) (x : D) :
    Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o = x} = matchProb (ν {x}) S.card
```

```lean
/-- Neal's non-indexical event: somebody, among the observers `S w` who share my coarse
history in world `w`, has exactly my detailed experience `x`. -/
def someMatch (S : W → Finset O) (x : D) : Set (W × (O → D)) :=
  {p | ∃ o ∈ S p.1, p.2 o = x}
```

```lean
theorem measurableSet_someMatch [MeasurableSpace W] [Countable O] [MeasurableSpace D]
    [MeasurableSingletonClass D] {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w})
    (x : D) : MeasurableSet (someMatch S x)
```

```lean
/-- The joint law of the world and of everyone's detail: `μ` for the world, independent
detail `ν` for every candidate observer. -/
noncomputable def detailLaw [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) : Measure (W × (O → D)) :=
  μ.prod (Measure.pi fun _ : O => ν)
```

```lean
/-- `P(world ∈ E ∧ somebody has my detailed experience x)`. -/
noncomputable def fncJoint [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) : ℝ≥0∞ :=
  detailLaw (O := O) μ ν (E ×ˢ Set.univ ∩ someMatch S x)
```

```lean
/-- **Full non-indexical conditioning** (Neal 2006, §2.3): `P(world ∈ E | somebody in the
world has exactly my memories)`, the memories being my coarse history (shared by the
observers `S w`) together with my fine detail `x`. -/
noncomputable def fncPost [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) : ℝ≥0∞ :=
  fncJoint μ ν S x E / fncJoint μ ν S x Set.univ
```

```lean
/-- The FNC weight of the world, closed form: `∫⁻_E 1 - (1 - ν{x})^{|S w|}`. -/
theorem fncJoint_eq [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) (x : D) {E : Set W}
    (hE : MeasurableSet E) :
    fncJoint μ ν S x E = ∫⁻ w in E, matchProb (ν {x}) (S w).card ∂μ
```

```lean
/-- The FNC posterior in closed form, for any per-observer match probability `p w` (which may
depend on the world, as Neal's `ε_A`, `ε_B` do) and any count `n w` of observers sharing my
coarse history: worlds are weighted by `1 - (1 - p w)^{n w}`. -/
noncomputable def fncPostOf [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (p : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProb (p w) (n w) ∂μ) / ∫⁻ w, matchProb (p w) (n w) ∂μ
```

```lean
/-- The FNC posterior of the detail model is the closed form with `p = ν{x}`, `n = |S w|`. -/
theorem fncPost_eq_fncPostOf [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) (x : D) {E : Set W}
    (hE : MeasurableSet E) :
    fncPost μ ν S x E = fncPostOf μ (fun w => (S w).card) (fun _ => ν {x}) E
```

```lean
/-- The population of the detail model: in `(w, d)` the observers `S w` are alive and observer
`o`'s stream is its detail `d o`. -/
def detailPop [DecidableEq O] (S : W → Finset O) : Population (W × (O → D)) O D where
  alive p o := decide (o ∈ S p.1)
  stream p o := [p.2 o]
```

```lean
theorem matching_detailPop_nonempty_iff [Fintype O] [DecidableEq O] [DecidableEq D]
    (S : W → Finset O) (x : D) (p : W × (O → D)) : (matching (detailPop S) [x] p).Nonempty ↔ p ∈ someMatch S x
```

```lean
/-- **FNC is `existPost` on a world that includes the fine detail.** Neal's conditioning is
exactly our existential (first-match) conditioning, `ContentAddressed.existPost`, once each
observer's random fine detail is part of the world. -/
theorem fncPost_eq_existPost [MeasurableSpace W] [Fintype O] [DecidableEq O] [MeasurableSpace D]
    [DecidableEq D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) :
    fncPost μ ν S x E = existPost (detailLaw μ ν) (detailPop S) [x] (E ×ˢ Set.univ)
```

```lean
/-- The same population read with only the coarse history (the empty detail history): FNC
without detail is conditioning on "somebody shares my coarse history". -/
theorem existPost_detailPop_nil [MeasurableSpace W] [Fintype O] [DecidableEq O] [MeasurableSpace D]
    [DecidableEq D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν] (S : W → Finset O)
    (E : Set W) :
    existPost (detailLaw μ ν) (detailPop S) [] (E ×ˢ Set.univ) =
      μ (E ∩ {w | (S w).Nonempty}) / μ {w | (S w).Nonempty}
```

```lean
/-- Neal's eq. (12) (his "SSA+SIA"): weight world `w` by `e w · n w`, the relative chance
`e w` that a given observer has my memories times the number `n w` who might. With `e = 1` it
is SIA by counting (`countPost`). -/
noncomputable def ssaSiaPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (e : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, e w * n w ∂μ) / ∫⁻ w, e w * n w ∂μ
```

```lean
/-- SIA by counting: weight each world by the number of observers who share my history. -/
noncomputable def countPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, (n w : ℝ≥0∞) ∂μ) / ∫⁻ w, (n w : ℝ≥0∞) ∂μ
```

```lean
theorem ssaSiaPost_one [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ssaSiaPost μ n (fun _ => 1) E = countPost μ n E
```

```lean
/-- With `n w = #{observers with history h}`, `countPost` is `ContentAddressed.siaPost`. -/
theorem countPost_matching [MeasurableSpace W] [Fintype O] [DecidableEq α]
    (μ : Measure W) (P : ContentAddressed.Population W O α) (h : List α) (E : Set W) :
    countPost μ (fun w => (ContentAddressed.matching P h w).card) E =
      ContentAddressed.siaPost μ P h E := rfl
```

```lean
/-- **Without detail randomness (`p = 1`) FNC is existential conditioning**: a world counts
once if anybody shares my history, however many do. -/
theorem fncPostOf_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (E : Set W) :
    fncPostOf μ n (fun _ => 1) E = μ (E ∩ {w | n w ≠ 0}) / μ {w | n w ≠ 0}
```

```lean
/-- `p = 1` FNC with the content-addressed count is `ContentAddressed.existPost`. -/
theorem fncPostOf_one_eq_existPost [MeasurableSpace W] [Fintype O] [DecidableEq α]
    (μ : Measure W) (P : ContentAddressed.Population W O α) (h : List α)
    (hn : Measurable fun w => (ContentAddressed.matching P h w).card) (E : Set W) :
    fncPostOf μ (fun w => (ContentAddressed.matching P h w).card) (fun _ => 1) E =
      ContentAddressed.existPost μ P h E
```

```lean
/-- **If at most one observer can share my history, FNC is SIA for every `ε > 0`**: the
detail probability cancels exactly. -/
theorem fncPostOf_of_le_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn1 : ∀ w, n w ≤ 1)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) (E : Set W) :
    fncPostOf μ n (fun _ => ε) E = countPost μ n E
```

```lean
/-- The detail-normalised FNC weight: `matchProb (t·e) n = t · fncDensity t e n`. -/
noncomputable def fncDensity (t e : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  e * ∑ k ∈ range n, (1 - t * e) ^ k
```

```lean
theorem matchProb_mul_eq {t e : ℝ≥0∞} (h : t * e ≤ 1) (n : ℕ) :
    matchProb (t * e) n = t * fncDensity t e n
```

```lean
theorem fncDensity_le (t e : ℝ≥0∞) (n : ℕ) : fncDensity t e n ≤ e * n
```

```lean
theorem measurable_fncDensity [MeasurableSpace W] (t : ℝ≥0∞) {e : W → ℝ≥0∞} (he : Measurable e)
    {n : W → ℕ} (hn : Measurable n) : Measurable fun w => fncDensity t (e w) (n w)
```

```lean
theorem tendsto_fncDensity {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0))
    {e : ℝ≥0∞} (he : e ≠ ∞) (n : ℕ) :
    Tendsto (fun i => fncDensity (t i) e n) l (𝓝 (e * n))
```

```lean
/-- **FNC tends to Neal's SSA+SIA formula (12)** as the chance of a detailed match goes to
zero. The per-observer match probability in world `w` is `t · e w`: `e w ≤ 1` is the relative
rarity of my memories in world `w` (Neal's `ε_A`, `ε_B` up to a common factor), `t → 0` is
"more detail". The hypotheses: the expected number of would-be matches `∫ e·n` is finite and
nonzero (Neal: "the universe is not excessively huge"). The limit is taken along any
countably generated filter on which `t → 0` with `t ≠ 0` eventually (`ε → 0⁺`, or `ε₀^m` as
`m → ∞`, see `tendsto_fncPostOf_pow`). -/
theorem tendsto_fncPostOf [MeasurableSpace W] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) {n : W → ℕ} (hn : Measurable n) {e : W → ℝ≥0∞} (he : Measurable e)
    (he1 : ∀ w, e w ≤ 1) (hfin : ∫⁻ w, e w * n w ∂μ ≠ ∞) (hpos : ∫⁻ w, e w * n w ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun w => t i * e w) E) l (𝓝 (ssaSiaPost μ n e E))
```

```lean
/-- **FNC tends to SIA** (constant detail probability `ε → 0`): OMN's claim, at full
generality for finite nonzero expected population. -/
theorem tendsto_fncPostOf_countPost [MeasurableSpace W] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 (countPost μ n E))
```

```lean
/-- **Conditioning on more observations converges to SIA.** If each further independent
detailed observation matches a given observer with probability `ε₀ ∈ (0, 1)`, then after `m`
of them the match probability is `ε₀^m`, and the FNC posterior tends to SIA as `m → ∞`. -/
theorem tendsto_fncPostOf_pow [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0) {ε₀ : ℝ≥0∞}
    (h0 : ε₀ ≠ 0) (h1 : ε₀ < 1) (E : Set W) :
    Tendsto (fun m : ℕ => fncPostOf μ n (fun _ => ε₀ ^ m) E) atTop (𝓝 (countPost μ n E))
```

```lean
/-- **At `ε = 1` FNC is the first-match bridge** (`ContentAddressed.firstTarget`). -/
theorem fncPostOf_one_eq_post_firstTarget [LinearOrder O] (μ : Measure W)
    (P : Population W O α) (h : List α) (hn : Measurable fun w => (matching P h w).card)
    (E : Set W) :
    fncPostOf μ (fun w => (matching P h w).card) (fun _ => 1) E =
      post μ P (firstTarget P h) h E
```

```lean
/-- **As `ε → 0` FNC tends to the halting bridge** "name an observer, output its stream if it
begins with `h`, else halt" (`ContentAddressed.predHalt`), which is SIA. -/
theorem tendsto_fncPostOf_post_predHalt {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) (P : Population W O α) (h : List α)
    (hn : Measurable fun w => (matching P h w).card)
    (hfin : ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ ≠ ∞)
    (hpos : ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ (fun w => (matching P h w).card) (fun _ => t i) E) l
      (𝓝 (post μ P (predHalt P (startsWith h)) h E))
```

```lean
/-- **For a history only `o` can have, FNC is the fixed-address bridge (SIA) at every
`ε ∈ (0, 1]`**: `General.labelPost` of `General.addressBridge`. The count of matching
observers is `0` or `1`, so the detail probability cancels and nothing needs a limit. -/
theorem fncPostOf_eq_labelPost_addressBridge [MeasurableSpace W] (μ : Measure W)
    (alive : W → O → Prop) [∀ w o, Decidable (alive w o)] (o : O)
    (hm : MeasurableSet {w | alive w o}) {E : Set W} (hE : MeasurableSet E) {ε : ℝ≥0∞}
    (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    fncPostOf μ (fun w => if alive w o then 1 else 0) (fun _ => ε) E =
      General.labelPost μ (General.addressBridge alive c) o E
```

```lean
/-- On the two-world space with the uniform prior, the posterior on `true` is
`m_true / (m_true + m_false)`. -/
theorem fncPostOf_bool (n : Bool → ℕ) (p : Bool → ℝ≥0∞) :
    fncPostOf (General.uniform Bool) n p {true} =
      matchProb (p true) (n true) / (matchProb (p true) (n true) + matchProb (p false) (n false))
```

```lean
theorem countPost_bool (n : Bool → ℕ) :
    countPost (General.uniform Bool) n {true} = (n true : ℝ≥0∞) / (n true + n false)
```

```lean
/-- Beauty's awakenings that share her coarse history (`true` = heads): Monday (`0`) only if
heads, Monday and Tuesday if tails. -/
def awake : Bool → Finset (Fin 2)
  | true => {0}
  | false => Finset.univ
```

```lean
theorem card_awake_true : (awake true).card = 1 := rfl
```

```lean
theorem card_awake_false : (awake false).card = 2 := rfl
```

```lean
theorem three_sub_eq {ε : ℝ≥0∞} (h : ε ≤ 1) : 3 - ε = 1 + (1 + (1 - ε))
```

```lean
/-- **Sleeping Beauty under FNC, exactly**: if each awakening independently has probability
`ε` of producing exactly the detailed experience Beauty now has, `P(heads) = 1/(3 - ε)`. -/
theorem fncPostOf_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} =
      (3 - ε)⁻¹
```

```lean
/-- The same in Neal's detail model: Beauty's detail is drawn from any law `ν`, and she
conditions on "some awakening has exactly my detail `x`". -/
theorem fncPost_beauty {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform Bool) ν awake x {true} = (3 - ν {x})⁻¹
```

```lean
/-- **`P(heads) → 1/3`** as the detail becomes fine (`ε → 0⁺`), via the general limit theorem. -/
theorem tendsto_fncPostOf_beauty :
    Tendsto (fun ε => fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε)
      {true}) (𝓝[>] 0) (𝓝 3⁻¹)
```

```lean
/-- **Identical experiences (`ε = 1`) give the halfer answer**: FNC without fine detail is
existential conditioning, and somebody is awake whatever the coin. -/
theorem fncPostOf_beauty_one :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => 1) {true} = 2⁻¹
```

```lean
/-- A false variant refuted: at any `ε > 0` FNC is **not** exactly SIA's `1/3` in Sleeping
Beauty; the agreement with SIA is only in the limit. -/
theorem fncPostOf_beauty_ne_third {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} ≠ 3⁻¹
```

```lean
/-- Worlds `(coin is heads, my mother's port is listed first in the Guide)`. -/
abbrev SailorWorld := Bool × Bool
```

```lean
/-- Observers who share my coarse history (the child of my mother, `0`; the other woman's
child `1` never does). I exist unless the coin lands heads and the other port is listed
first. -/
def sailorShared (w : SailorWorld) : Finset (Fin 2) :=
  if w.1 = true ∧ w.2 = false then ∅ else {0}
```

```lean
/-- After reading the Guide and finding my port listed first, my history is shared only in
worlds where it is listed first. -/
def sailorTold (w : SailorWorld) : Finset (Fin 2) :=
  if w.2 = true then {0} else ∅
```

```lean
/-- The event "the coin landed heads". -/
def sailorHeads : Set SailorWorld := {w | w.1 = true}
```

```lean
theorem countPost_sailor (S : SailorWorld → Finset (Fin 2)) :
    countPost (General.uniform SailorWorld) (fun w => (S w).card) sailorHeads =
      ((S (true, true)).card + (S (true, false)).card : ℝ≥0∞) /
        ((S (true, true)).card + (S (true, false)).card + (S (false, true)).card +
          (S (false, false)).card)
```

```lean
/-- **The Sailor's Child: `P(heads) = 1/3`** under FNC, for every detail law `ν` and every
detailed experience `x` of positive probability. No limit is needed: only one child can share
my history, so the detail probability cancels. -/
theorem fncPost_sailor {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform SailorWorld) ν sailorShared x sailorHeads = 3⁻¹
```

```lean
/-- **After reading the Guide** (my port is listed first): `P(heads) = 1/2`, Neal's analogue
of Beauty being told it is Monday. -/
theorem fncPost_sailor_told {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform SailorWorld) ν sailorTold x sailorHeads = 2⁻¹
```

```lean
/-- A strict inequality between finite sums of extended reals, from termwise `≤` and one `<`. -/
theorem sum_lt_sum_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞} (hf : ∑ i ∈ s, f i ≠ ∞)
    (hle : ∀ i ∈ s, f i ≤ g i) {i : ι} (hi : i ∈ s) (hlt : f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i
```

```lean
/-- Beauty's FNC credence on the coarse history alone ("somebody is awake") is `1/2`: as
existential conditioning on the detail-model population. -/
theorem existPost_beauty_coarse [DecidableEq D] :
    existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) []
      ({true} ×ˢ Set.univ) = 2⁻¹
```

```lean
/-- Beauty's FNC credence after noticing her detail `x`, as existential conditioning on the
same population: `1/(3 - ν{x})`, or `0` if `ν{x} = 0`. Every value is below `1/2` unless the
detail is certain. -/
theorem existPost_beauty_detail_lt [MeasurableSingletonClass D] [DecidableEq D] (x : D)
    (hx : ν {x} ≠ 1) :
    existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [x] ({true} ×ˢ Set.univ) <
      2⁻¹
```

```lean
/-- **FNC violates the law of total probability (Armstrong; OMN).** On one population with
detail in the world, Beauty's credence in heads on her coarse history is `1/2`
(`existPost_beauty_coarse`), but after *any* further observation `x` it is below `1/2`
(`existPost_beauty_detail_lt`). So no probability distribution `q` over her next observation
averages the updated credences back to the current one: she can predict the direction of her
update. Detail-free existential conditioning (`ContentAddressed.existPost`) has the same
defect, since this *is* `existPost`. The only escape is a detail that is certain (`ν{x} = 1`
for some `x`), i.e. no detail randomness at all. -/
theorem beauty_not_lawOfTotalProbability [MeasurableSingletonClass D] [DecidableEq D]
    [Fintype D] (hν : ∀ x, ν {x} ≠ 1) (q : D → ℝ≥0∞) (hq : ∑ x, q x = 1) :
    ∑ x, q x * existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [x]
        ({true} ×ˢ Set.univ) ≠
      existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [] ({true} ×ˢ Set.univ)
```

```lean
/-- **FNC's "probability of my next observation" sums to more than one.** The events "somebody
has detail `x`" overlap (two awakenings can see different details), so
`Σ_x P(somebody has detail x) = 3/2 - (1/2)·Σ_x ν{x}²`. -/
theorem beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] :
    ∑ x, fncJoint (General.uniform Bool) ν awake x Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 = 1 + 2⁻¹
```

```lean
/-- Unless the detail is certain, those "probabilities" of Beauty's next observation sum to
strictly more than one. -/
theorem one_lt_beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] (hν : ∀ x, ν {x} ≠ 1) :
    1 < ∑ x, fncJoint (General.uniform Bool) ν awake x Set.univ
```

```lean
/-- Non-vacuity of the hypothesis `∀ x, ν{x} ≠ 1`: a fair binary detail (a fly crawling up or
down) satisfies it, so `beauty_not_lawOfTotalProbability` and
`one_lt_beauty_predictive_mass` apply to it. -/
theorem uniform_bool_singleton_ne_one (x : Bool) : General.uniform Bool {x} ≠ 1
```


## `SOA/FourWorld.lean`

```lean
theorem quantifies over **all** kernels `K` and, where possible, over **all** bridges.
Stuart's Figures 1, 2 and 3 are three kernels: room label after model validation; divergent
Amsterdam and Boston childhoods; room label before validation.
-/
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
structure -/
```

```lean
theorem Coin.sum_eq {M : Type*} [AddCommMonoid M] (f : Coin → M) : ∑ c, f c = f .H + f .T
```

```lean
theorem Side.sum_eq {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ x, f x = f .A + f .B
```

```lean
theorem World.sum_eq {M : Type*} [AddCommMonoid M] (f : World → M) :
    ∑ w, f w = f ⟨.H, .A⟩ + f ⟨.H, .B⟩ + f ⟨.T, .A⟩ + f ⟨.T, .B⟩
```

```lean
theorem World.card_eq : Fintype.card World = 4 := rfl
```

```lean
theorem Side.card_eq : Fintype.card Side = 2 := rfl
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
/-- The prior: uniform on the four worlds. -/
noncomputable abbrev prior : Measure World := General.uniform World
```

```lean
theorem prior_singleton (w : World) : prior {w} = 4⁻¹
```

```lean
/-- Program weights are nonnegative. -/
def Bridge.Nonneg (b : Bridge) : Prop := ∀ w r, 0 ≤ b.sel w r
```

```lean
/-- The bridge as a `General.Bridge`: its weight on occupied places (an empty place outputs
no experimental stream). -/
noncomputable def Bridge.toGeneral (b : Bridge) : General.Bridge World Side :=
  ⟨fun w r => if occupied w r then ENNReal.ofReal (b.sel w r) else 0⟩
```

```lean
/-- The life kernel with values in `ℝ≥0∞`. -/
noncomputable def liftKernel (K : Side → Hist → ℚ) : Side → Hist → ℝ≥0∞ :=
  fun r h => ENNReal.ofReal (K r h)
```

```lean
/-- The event "the coin landed heads". -/
def heads : Set World := {w | w.coin = .H}
```

```lean
theorem weight_nonneg {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (w : World) : 0 ≤ weight b K h w
```

```lean
theorem ofReal_weight {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (w : World) :
    ENNReal.ofReal (weight b K h w) =
      (∑ r, b.toGeneral.sel w r * liftKernel K r h) * prior {w}
```

```lean
/-- `General.joint` of the embedded model is the rational weight. -/
theorem joint_toGeneral {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (E : Set World) :
    General.joint prior b.toGeneral (liftKernel K) h E =
      ∑ w, E.indicator (fun w => ENNReal.ofReal (weight b K h w)) w
```

```lean
theorem ofReal_massH {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (massH b K h) = General.joint prior b.toGeneral (liftKernel K) h heads
```

```lean
theorem ofReal_likelihood {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (likelihood b K h) =
      General.joint prior b.toGeneral (liftKernel K) h Set.univ
```

```lean
/-- `ofReal (a / b) = ofReal a / ofReal b` when `0 ≤ a ≤ b` (both sides vanish if `b = 0`). -/
theorem ofReal_div_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b
```

```lean
/-- **This file's posterior is `General.post`** at the uniform prior, for the event "heads". -/
theorem ofReal_post {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) :
    ENNReal.ofReal (post b K h) = General.post prior b.toGeneral (liftKernel K) h heads
```

```lean
theorem labelPost_nonneg {b : Bridge} (hb : b.Nonneg) : 0 ≤ labelPost b
```

```lean
/-- **This file's `labelPost` is `General.labelPost`** for the `A`-observer and "heads". -/
theorem ofReal_labelPost {b : Bridge} (hb : b.Nonneg) :
    ENNReal.ofReal (labelPost b) = General.labelPost prior b.toGeneral .A heads
```

```lean
/-- **Master formula.** For any history `h` that only the `A`-observer can have (the room
plaque says `A`; or a whole Amsterdam childhood), under any kernel `K`, the posterior on
heads is fixed by the bridge alone. This is `General.post_eq_labelPost_of_exclusive`. -/
theorem post_eq_labelPost_of_A_history {b : Bridge} (hb : b.Nonneg) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) (h : Hist) (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post b K h = labelPost b
```

```lean
/-- **Figures 1, 2 and 3 are the same problem under any one bridge.** Two `A`-only
histories, under two different life kernels (late room label, early room label, divergent
Amsterdam and Boston childhoods, validation early or late), give the same posterior. -/
theorem post_eq_post_of_A_history {b : Bridge} (hb : b.Nonneg)
    {H₁ H₂ : Type} {K₁ : Side → H₁ → ℚ} {K₂ : Side → H₂ → ℚ} (hK₁ : ∀ r h, 0 ≤ K₁ r h)
    (hK₂ : ∀ r h, 0 ≤ K₂ r h) {h₁ : H₁} {h₂ : H₂}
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
theorem post_eq_of_shared_history (b : Bridge) (K : Side → Hist → ℚ) (h : Hist)
    (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h =
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B) /
      (b.sel ⟨.H, .A⟩ .A + b.sel ⟨.H, .B⟩ .B + b.sel ⟨.T, .A⟩ .A + b.sel ⟨.T, .A⟩ .B
        + b.sel ⟨.T, .B⟩ .A + b.sel ⟨.T, .B⟩ .B)
```

```lean
/-- **Stuart's §1.8, done by the formalism.** For a symmetric bridge, learning the room
label (early or late) leaves `P(H)` exactly where it was before the label. -/
theorem post_eq_labelPost_of_symmetric (b : Bridge) (hs : b.Symmetric)
    (K : Side → Hist → ℚ) (h : Hist) (hAB : K .A h = K .B h) (hA : K .A h ≠ 0) :
    post b K h = labelPost b
```

```lean
theorem labelPost_eq_half_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
    labelPost b = 1 / 2 ↔ sHA b = sTA b + sTB b
```

```lean
theorem labelPost_eq_third_iff (b : Bridge) (hpos : 0 < sHA b + sTA b + sTB b) :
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
theorem labelPost_const (c : ℚ) (hc : c ≠ 0) : labelPost ⟨fun _ _ => c⟩ = 1 / 3
```

```lean
theorem labelPost_slot : labelPost slot = 1 / 3 := labelPost_const _ (by norm_num)
```

```lean
theorem labelPost_census : labelPost census = 1 / 2
```

```lean
theorem labelPost_censusAmong (n : ℕ) :
    labelPost (censusAmong n) = ((n : ℚ) + 2) / (3 * n + 4)
```

```lean
/-- Its distance from `1/3` is exactly `2 / (3(3n+4))`. At `n = 0` it is `1/2`. -/
theorem labelPost_censusAmong_sub_third (n : ℕ) :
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
theorem slot_nonneg : slot.Nonneg := fun _ _ => by norm_num [slot]
```

```lean
theorem census_nonneg : census.Nonneg := fun w _ => by
  cases h : w.coin <;> norm_num [census, h]
```

```lean
/-- The occupants of a world: the reference class of the census bridge. -/
def occupants (w : World) : Finset Side :=
  match w.coin with
  | .H => {w.aux}
  | .T => Finset.univ
```

```lean
/-- A constant bridge is `General.addressBridge` on the occupants. -/
theorem toGeneral_const (c : ℚ) :
    (⟨fun _ _ => c⟩ : Bridge).toGeneral = General.addressBridge occupied (ENNReal.ofReal c)
```

```lean
/-- **Fixed-address bridges are SIA** (`General.labelPost_addressBridge`). -/
theorem ofReal_labelPost_const {c : ℚ} (hc : 0 < c) :
    ENNReal.ofReal (labelPost ⟨fun _ _ => c⟩) = General.siaPost prior occupied .A heads
```

```lean
/-- The census bridge is `General.censusBridge` on the occupants. -/
theorem toGeneral_census : census.toGeneral = General.censusBridge occupants
```

```lean
/-- **The census bridge is SSA** with the occupants as reference class
(`General.labelPost_censusBridge`). -/
theorem ofReal_labelPost_census :
    ENNReal.ofReal (labelPost census) = General.ssaPost prior occupants .A heads
```

```lean
/-- **Validation cannot decide between the slot and the census bridge.** For every
`A`-only history under every kernel, the slot bridge's likelihood is exactly `3/4` of the
census bridge's. A lifetime of observation (validation included) multiplies both by the
same factor. -/
theorem likelihood_slot_div_census_of_A_history (K : Side → Hist → ℚ) (h : Hist)
    (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    likelihood slot K h / likelihood census K h = 3 / 4
```

```lean
/-- The same ratio before the label. Both bridges see the same observer's stream; they
differ only in how much weight the slot bridge spends on empty rooms, which is fixed by the
setup. So "validation", however long, never moves the odds between them. -/
theorem likelihood_slot_div_census_of_shared (K : Side → Hist → ℚ) (h : Hist)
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
theorem labelPost_mix_slot_census (a c : ℚ) (hc : 0 ≤ c) (hac : 0 < a + c) :
    labelPost (mix a c slot census) = (a + 2 * c) / (3 * a + 4 * c)
```

```lean
/-- A rational mixture of nonnegative bridges is `General.mix`. -/
theorem toGeneral_mix {a c : ℚ} (ha : 0 ≤ a) (hc : 0 ≤ c) {b₁ b₂ : Bridge} (hb₁ : b₁.Nonneg)
    (hb₂ : b₂.Nonneg) :
    (mix a c b₁ b₂).toGeneral =
      General.mix ![ENNReal.ofReal a, ENNReal.ofReal c] ![b₁.toGeneral, b₂.toGeneral]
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
theorem divergentLives_nonneg (r : Side) (h : ℕ × Side) : 0 ≤ divergentLives r h
```

```lean
/-- A kernel for the time before the label: both observers share every history. -/
def sharedLife : Side → ℕ → ℚ := fun _ n => 1 / ((n : ℚ) + 2)
```


## `SOA/General.lean`

```lean
class `R`
  is **exactly SSA with reference class `R`**, for every `R`; `sum_censusBridge_sel` is the
  substantive fact behind it (the census hands out total weight one in every world).
* `post_mix_of_exclusive`: `P_L` sums over bridges, so the SOA answer is
  `Σ aᵢ ∫⁻_E selᵢ / Σ aᵢ Zᵢ`, with `Zᵢ = ∫⁻ selᵢ(·, o)`. That is an average of the SSA and SIA
  answers, weighted by description length (`aᵢ`) times an evidence factor `Zᵢ` that is the
  same for every `o`-only history. Experience after one becomes distinguishable cannot
  move the weights.
* `tendsto_labelPost_dilutedBy`: SSA with a reference class diluted by bystanders tends to SIA as
  the bystander counts grow, when the counts in different worlds differ by amounts that stay
  bounded (count `a k + d w`); `tendsto_labelPost_diluted` is the case of equal counts.
  `tendsto_labelPost_dilutedBy_headsOnly` and `labelPost_dilutedBy_proportional` show that the
  condition
  cannot be dropped: bystanders in heads worlds only give limit `0`, and counts `k` versus
  `2k + 1` (both tending to infinity uniformly) give `2/3`, while SIA gives `1/2`.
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
theorem joint_eq_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    joint μ b K h E = (∫⁻ w in E, b.sel w o ∂μ) * K o h
```

```lean
/-- **Life history cancels.** This uses that the life kernel `K o h` does not depend on the
world; see `postDep_eq_labelPost_of_exclusive` for the condition with a world-dependent kernel
and `postDep_ne_labelPost_example` for the failure without it. -/
theorem post_eq_labelPost_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    post μ b K h E = labelPost μ b o E
```

```lean
/-- **Timing of validation, divergence of lives: irrelevant.** -/
theorem post_eq_post_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) {H₁ H₂ : Type*}
    (K₁ : O → H₁ → ℝ≥0∞) (K₂ : O → H₂ → ℝ≥0∞) (o : O) (h₁ : H₁) (h₂ : H₂)
    (hx₁ : Exclusive K₁ o h₁) (hx₂ : Exclusive K₂ o h₂) (E : Set W) :
    post μ b K₁ h₁ E = post μ b K₂ h₂ E
```

```lean
/-- The uniform law on a finite world space (`Ω = |W|` equiprobable worlds). -/
noncomputable def uniform (W : Type*) [Fintype W] [MeasurableSpace W] : Measure W :=
  (Fintype.card W : ℝ≥0∞)⁻¹ • Measure.count
```

```lean
theorem uniform_singleton [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Nonempty W] (w : W) : uniform W {w} = (Fintype.card W : ℝ≥0∞)⁻¹
```

```lean
/-- On a finite world space, integrals over an event are finite sums. -/
theorem lintegral_restrict_fintype [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure W) (S : Set W) (g : W → ℝ≥0∞) :
    ∫⁻ w in S, g w ∂μ = ∑ w, S.indicator g w * μ {w}
```

```lean
/-- `P_L`-weight of "world in `E`, output begins with `h`" when the life kernel may depend on
the world: `K w o h`. -/
noncomputable def jointDep [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (h : H) (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * K w o h ∂μ
```

```lean
/-- `P(world ∈ E | h)` with a world-dependent life kernel. -/
noncomputable def postDep [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (h : H) (E : Set W) : ℝ≥0∞ :=
  jointDep μ b K h E / jointDep μ b K h Set.univ
```

```lean
theorem postDep_const [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    postDep μ b (fun _ => K) h E = post μ b K h E := rfl
```

```lean
/-- **Life history cancels, under the exact condition it needs.** If in every world only `o`
can have the history `h`, and `o`'s weight for `h` is the same number `k` in every world, the
posterior is the label posterior. -/
theorem postDep_eq_labelPost_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (o : O) (h : H)
    (hother : ∀ w o', o' ≠ o → K w o' h = 0) {k : ℝ≥0∞} (hk : ∀ w, K w o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (E : Set W) :
    postDep μ b K h E = labelPost μ b o E
```

```lean
/-- **Without that condition the cancellation fails.** Two equiprobable worlds, one observer
who exists in both with the same bridge weight, so the label posterior on `true` is `1/2`; but
her history is twice as likely in world `true`, so the posterior is `2/3`. -/
theorem postDep_ne_labelPost_example :
    postDep Measure.count (⟨fun _ _ => 1⟩ : Bridge Bool Unit)
        (fun w _ _ => bif w then 1 else 2⁻¹) () {true} = (1 + 2⁻¹)⁻¹ ∧
      labelPost Measure.count (⟨fun _ _ => 1⟩ : Bridge Bool Unit) () {true} = 2⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ 2⁻¹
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
theorem labelPost_addressBridge [MeasurableSpace W]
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
Together with `labelPost_addressBridge`: each bridge program inside `P_L` implements one classical
theory, so choosing the bridge is choosing the theory. -/
theorem labelPost_censusBridge [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (o : O) (E : Set W) :
    labelPost μ (censusBridge R) o E = ssaPost μ R o E := rfl
```

```lean
/-- A bridge census over `R` gives the census-bridge weight `1/|R w|` only to members, and the
total weight it hands out in each world is exactly one whenever `R w` is nonempty. That
normalisation is what makes it SSA, and it is the only difference from `addressBridge`. -/
theorem sum_censusBridge_sel [Fintype O] [DecidableEq O] (R : W → Finset O) (w : W) (hne : (R
    w).Nonempty) :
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
theorem post_mix_of_exclusive [MeasurableSpace W] [Fintype O] {ι : Type*} [Fintype ι]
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
`labelPost_dilutedBy_proportional` has bystander counts `k` and `2k + 1` (both `→ ∞` uniformly)
and limit `2/3 ≠ 1/2`, and `tendsto_labelPost_dilutedBy_headsOnly` puts bystanders in heads worlds
only (limit `0`). -/
theorem tendsto_labelPost_dilutedBy [MeasurableSpace W] [DecidableEq O]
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
on the world: `tendsto_labelPost_dilutedBy`. -/
theorem tendsto_labelPost_diluted [MeasurableSpace W] [DecidableEq O]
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
theorem tendsto_labelPost_dilutedBy_headsOnly :
    Filter.Tendsto (fun k : ℕ => labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit)) fun w => bif w then k else 0)
        () {true}) Filter.atTop (nhds 0) ∧
      siaPost Measure.count (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) ()
        {true} ≠ 0
```

```lean
/-- Bystander counts `k` in heads worlds and `2k + 1` in tails worlds: both go to infinity
uniformly, yet the SSA answer is `(1 + 2⁻¹)⁻¹ = 2/3` at every stage, not SIA's `1/2`. -/
theorem labelPost_dilutedBy_proportional (k : ℕ) :
    labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit))
          fun w => bif w then k else 2 * k + 1) () {true} = (1 + 2⁻¹)⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ siaPost Measure.count
        (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) () {true}
```


## `SOA/Infinite.lean`

```lean
/-- **Ratios of integrals converge under domination.** If `F i → f` pointwise, `F i ≤ g` with
`∫ g < ∞`, and `∫ f ≠ 0`, the normalised weights converge. -/
theorem tendsto_ratio_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] (μ : Measure W) {F : ι → W → ℝ≥0∞} {f g : W → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (hle : ∀ i w, F i w ≤ g w) (hlim : ∀ w, Tendsto (fun i => F i w) l (𝓝 (f w)))
    (hg : ∫⁻ w, g w ∂μ ≠ ∞) (hpos : ∫⁻ w, f w ∂μ ≠ 0) (E : Set W) :
    Tendsto (fun i => (∫⁻ w in E, F i w ∂μ) / ∫⁻ w, F i w ∂μ) l
      (𝓝 ((∫⁻ w in E, f w ∂μ) / ∫⁻ w, f w ∂μ))
```

```lean
/-- **Mass escapes when the approximated total is infinite.** If `f i → f` pointwise,
`∫ f = ∞`, and the event `E` has `∫_E F i ≤ C < ∞` throughout, then the normalised weight of
`E` tends to `0`: every such event loses all its probability in the limit. (Fatou.) -/
theorem tendsto_ratio_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (μ : Measure W) {F : ι → W → ℝ≥0∞} {f : W → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (hlim : ∀ w, Tendsto (fun i => F i w) l (𝓝 (f w))) (hinf : ∫⁻ w, f w ∂μ = ∞) {E : Set W}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hE : ∀ i, ∫⁻ w in E, F i w ∂μ ≤ C) :
    Tendsto (fun i => (∫⁻ w in E, F i w ∂μ) / ∫⁻ w, F i w ∂μ) l (𝓝 0)
```

```lean
/-- With infinitely many independent chances, a detail of positive probability is certain to
occur: **somebody with my exact memories exists with probability one** (Neal §7.2). -/
theorem infinitePi_someMatch {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i, d i = x} = 1
```

```lean
/-- The chance that somebody among `n ≤ ∞` independent candidates matches. For infinitely many
it is **stipulated** to be `1` for every `ε`, including `ε = 0` (where no candidate can match);
for `ε ≠ 0` this agrees with `infinitePi_someMatch` and with the limit of finite truncations
(`tendsto_matchProbE`). -/
noncomputable def matchProbE (ε : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ :=
  if n = ⊤ then 1 else matchProb ε n.toNat
```

```lean
theorem tendsto_matchProb_atTop {ε : ℝ≥0∞} (h0 : ε ≠ 0) :
    Tendsto (fun n : ℕ => matchProb ε n) atTop (𝓝 1)
```

```lean
/-- Truncations converge: if finite counts `n k` tend to `n ≤ ∞` (eventually equal when `n` is
finite, unbounded when it is infinite), the match probabilities converge to `matchProbE`. -/
theorem tendsto_matchProbE {ε : ℝ≥0∞} (h0 : ε ≠ 0) {a : ℕ → ℕ} {n : ℕ∞}
    (ha : Tendsto (fun k => (a k : ℕ∞)) atTop (𝓝 n)) :
    Tendsto (fun k => matchProb ε (a k)) atTop (𝓝 (matchProbE ε n))
```

```lean
/-- FNC with populations that may be infinite: a world with infinitely many candidates who
share my coarse history has match probability `1`. -/
noncomputable def fncPostE (μ : Measure W) (n : W → ℕ∞) (ε : ℝ≥0∞) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProbE ε (n w) ∂μ) / ∫⁻ w, matchProbE ε (n w) ∂μ
```

```lean
theorem matchProb_le_one (ε : ℝ≥0∞) (n : ℕ) : matchProb ε n ≤ 1 := tsub_le_self
```

```lean
theorem matchProbE_le_one (ε : ℝ≥0∞) (n : ℕ∞) : matchProbE ε n ≤ 1
```

```lean
/-- One candidate already gives match probability `ε`. -/
theorem le_matchProbE {ε : ℝ≥0∞} (h1 : ε ≤ 1) {n : ℕ∞} (hn : 1 ≤ n) : ε ≤ matchProbE ε n
```

```lean
/-- **FNC in an infinite world is the limit of every truncation.** If finite counts `a k w`
converge to the (possibly infinite) population `n w` in every world, the FNC posteriors of the
truncations converge to `fncPostE`: the *limit* does not depend on how the infinite worlds are
truncated. The value at a finite truncation does (`fncPostOf_trunc_beauty`). -/
theorem tendsto_fncPostOf_trunc (μ : Measure W) [IsFiniteMeasure μ] {n : W → ℕ∞}
    {a : ℕ → W → ℕ} (ha : ∀ k, Measurable (a k))
    (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w))) {ε : ℝ≥0∞} (h0 : ε ≠ 0)
    (hpos : ∫⁻ w, matchProbE ε (n w) ∂μ ≠ 0) (E : Set W) :
    Tendsto (fun k => fncPostOf μ (a k) (fun _ => ε) E) atTop (𝓝 (fncPostE μ n ε E))
```

```lean
/-- **Neal §7.2: if every world is infinite, FNC is the prior.** Somebody with my memories
exists with probability one whatever else is true, so conditioning on it changes nothing. There
is no `ε ≠ 0` hypothesis because `matchProbE ε ⊤ = 1` is stipulated, even for `ε = 0`. -/
theorem fncPostE_top (μ : Measure W) {ε : ℝ≥0∞} (E : Set W) :
    fncPostE μ (fun _ => ⊤) ε E = μ E / μ Set.univ
```

```lean
/-- **Neal §6: FNC's preference for bigger worlds is bounded.** Any event on which some
candidate shares my coarse history keeps at least `ε` times its prior probability, however
large (even infinite) the populations elsewhere. -/
theorem fncPostE_ge (μ : Measure W) [IsFiniteMeasure μ] {n : W → ℕ∞} (hn : Measurable n)
    {ε : ℝ≥0∞} (h1 : ε ≤ 1) {E : Set W} (hnE : ∀ w ∈ E, 1 ≤ n w) :
    ε * (μ E / μ Set.univ) ≤ fncPostE μ n ε E
```

```lean
/-- **SIA, by contrast, loses every hypothesis whose population stays bounded.** If the
truncated counts `a k` converge to populations with infinite expected size (`∫ n = ∞`: an
infinite world of positive prior, or Armstrong's finite worlds with `4ⁿ` people and prior
`2⁻ⁿ`), every event whose truncated SIA weight stays bounded gets SIA probability `→ 0`, for
every truncation scheme. -/
theorem tendsto_countPost_trunc_zero (μ : Measure W) {n : W → ℕ∞} {a : ℕ → W → ℕ}
    (ha : ∀ k, Measurable (a k)) (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w)))
    (hinf : ∫⁻ w, (n w : ℝ≥0∞) ∂μ = ∞) {E : Set W} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hE : ∀ k, ∫⁻ w in E, (a k w : ℝ≥0∞) ∂μ ≤ C) :
    Tendsto (fun k => countPost μ (a k) E) atTop (𝓝 0)
```

```lean
/-- **FNC with an infinite expected population: as the detail sharpens, every hypothesis of
bounded expected population loses all its probability.** This is SIA's divergence
(`tendsto_countPost_trunc_zero`) reappearing as the limit `ε → 0`; at every fixed `ε > 0` the
FNC posterior is still a probability. -/
theorem tendsto_fncPostOf_zero (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hinf : ∫⁻ w, (n w : ℝ≥0∞) ∂μ = ∞) {E : Set W} (hE : ∫⁻ w in E, (n w : ℝ≥0∞) ∂μ ≠ ∞)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {t : ι → ℝ≥0∞}
    (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 0)
```

```lean
/-- Armstrong's prior on worlds `m : ℕ`: weight `2⁻ᵐ`. -/
noncomputable def halvingPrior : Measure ℕ := Measure.count.withDensity fun m => 2⁻¹ ^ m
```

```lean
/-- World `m` has `4ᵐ` copies of the agent. -/
def fourPow (m : ℕ) : ℕ := 4 ^ m
```

```lean
theorem lintegral_halvingPrior (f : ℕ → ℝ≥0∞) :
    ∫⁻ m, f m ∂halvingPrior = ∑' m, 2⁻¹ ^ m * f m
```

```lean
theorem halvingPrior_univ : halvingPrior Set.univ = 2
```

```lean
/-- The expected population is infinite: `∑ 2⁻ᵐ 4ᵐ = ∑ 2ᵐ = ∞`. -/
theorem lintegral_fourPow : ∫⁻ m, (fourPow m : ℝ≥0∞) ∂halvingPrior = ∞
```

```lean
/-- Truncation of Armstrong's example at world `k`: worlds beyond `k` are dropped. -/
def fourPowTrunc (k m : ℕ) : ℕ := if m ≤ k then 4 ^ m else 0
```

```lean
/-- **Armstrong's divergent reweighting, for SIA**: along the truncations, every world's SIA
probability tends to `0`, so SIA has no limit distribution although every world is finite. -/
theorem countPost_fourPowTrunc_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k => countPost halvingPrior (fourPowTrunc k) {m₀}) atTop (𝓝 0)
```

```lean
/-- **The same example under FNC**: at every `ε > 0` the posterior is a probability, but as the
detail sharpens every world's probability tends to `0`. -/
theorem fncPostOf_fourPow_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k : ℕ => fncPostOf halvingPrior fourPow (fun _ => 2⁻¹ ^ k) {m₀}) atTop
      (𝓝 0)
```

```lean
/-- **Infinite Sleeping Beauty under FNC is the prior `1/2`** (Neal §7.2), and every
truncation (here `k` heads-Beauties against `2k` tails-Beauties) converges to it. The finite
problem gives `1/(3 - ε)` (`FNC.fncPostOf_beauty`). -/
theorem fnc_infiniteBeauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) :
    fncPostE (General.uniform Bool) (fun _ => ⊤) ε {true} = 2⁻¹ ∧
      Tendsto (fun k : ℕ => fncPostOf (General.uniform Bool) (fun w => bif w then k else 2 * k)
        (fun _ => ε) {true}) atTop (𝓝 2⁻¹)
```

```lean
/-- **A finite truncation of Infinite Sleeping Beauty is not the limit.** With `k` heads- and
`2k` tails-candidates and detail probability `ε ≠ 0`, heads gets `1/(2 + (1-ε)^k)`. This is close
to `1/3` when `εk ≪ 1` (Neal's regime) and tends to the limit `1/2` only as `k → ∞`: the limits
`ε → 0` and `k → ∞` do not commute. (Fable audit, 2026-11-30.) -/
theorem fncPostOf_trunc_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    fncPostOf (General.uniform Bool) (fun w => bif w then k else 2 * k) (fun _ => ε) {true} =
      (2 + (1 - ε) ^ k)⁻¹
```

```lean
/-- An agent of Infinite Sleeping Beauty: `(galaxy, room)`, with room `false` = room 1. -/
abbrev Agent := ℕ × Bool
```

```lean
/-- Heads (`true`): every galaxy has a Beauty in room 1 only; tails: in both rooms. -/
def isbAlive (w : Bool) (x : Agent) : Prop := w = false ∨ x.2 = false
```

```lean
/-- A finite window of the infinite world: room 1 of the first `a` galaxies and room 2 of the
first `b`. Every agent lies in all large enough windows of the family `a = α(k+1)`,
`b = β(k+1)` (`mem_window_eventually`). -/
def window (a b : ℕ) : Finset Agent := range a ×ˢ {false} ∪ range b ×ˢ {true}
```

```lean
/-- The Beauties of world `w` inside the window. -/
def isbRef (a b : ℕ) (w : Bool) : Finset Agent := (window a b).filter (isbAlive w)
```

```lean
theorem isbRef_true (a b : ℕ) : isbRef a b true = range a ×ˢ {false}
```

```lean
theorem isbRef_false (a b : ℕ) : isbRef a b false = window a b
```

```lean
theorem card_isbRef_true (a b : ℕ) : (isbRef a b true).card = a
```

```lean
theorem card_isbRef_false (a b : ℕ) : (isbRef a b false).card = a + b
```

```lean
/-- The windows `α(k+1) × β(k+1)` exhaust the infinite population. -/
theorem mem_window_eventually {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (x : Agent) :
    ∀ᶠ k in atTop, x ∈ window (α * (k + 1)) (β * (k + 1))
```

```lean
theorem inv_div_inv_add {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ∞) (hy0 : y ≠ 0) (hyt : y ≠ ∞) :
    x⁻¹ / (x⁻¹ + y⁻¹) = y / (x + y)
```

```lean
/-- **SIA on a window**: `a` heads-Beauties against `a + b` tails-Beauties give heads
`a/(2a + b)`. Along the exhausting windows `α(k+1) × β(k+1)` this is the constant
`α/(2α + β)`: every rational in `(0, 1/2)` is the SIA "answer" for the *same* infinite world,
depending only on how it is exhausted (post III, problem 2). The dependence needs windows that
split galaxies (`α ≠ β`); exhausting by whole galaxies (`α = β`) always gives `1/3`. -/
theorem countPost_window (a b : ℕ) :
    countPost (General.uniform Bool) (fun w => (isbRef a b w).card) {true} =
      (a : ℝ≥0∞) / (2 * a + b)
```

```lean
/-- **SSA on a window**, reference class "the Beauties", for "I am the Beauty in room 1 of
galaxy 0": heads `(a + b)/(2a + b)`; along exhausting windows any rational in `(1/2, 1)`.
SSA's `|D|/|C|` ratios are `1/∞` in the infinite world, and their truncations depend on the
exhaustion. -/
theorem ssaPost_window {a : ℕ} (ha : 0 < a) (b : ℕ) :
    General.ssaPost (General.uniform Bool) (isbRef a b) ((0 : ℕ), false) {true} =
      ((a + b : ℕ) : ℝ≥0∞) / (2 * a + b)
```

```lean
/-- The galaxy pairing `α = β` gives SIA `1/3` and SSA (room 1) `2/3`; `α = 2β` gives `2/5` and
`3/5`. The infinite world alone does not determine either theory's answer once windows that split
galaxies are allowed; every exhaustion by whole galaxies gives the `α = β` values. -/
theorem window_answers_differ :
    countPost (General.uniform Bool) (fun w => (isbRef 1 1 w).card) {true} = 3⁻¹ ∧
      countPost (General.uniform Bool) (fun w => (isbRef 2 1 w).card) {true} = 2 / 5 ∧
      General.ssaPost (General.uniform Bool) (isbRef 1 1) ((0 : ℕ), false) {true} = 2 / 3 ∧
      General.ssaPost (General.uniform Bool) (isbRef 2 1) ((0 : ℕ), false) {true} = 3 / 5
```

```lean
/-- The scaled windows give the same answer at every stage `k`, so each scale is an
exhaustion with its own SIA limit. -/
theorem countPost_window_scale (α β k : ℕ) :
    countPost (General.uniform Bool) (fun w => (isbRef (α * (k + 1)) (β * (k + 1)) w).card)
      {true} = countPost (General.uniform Bool) (fun w => (isbRef α β w).card) {true}
```

```lean
/-- **Window frequencies in the form of the "errors" distribution** (a reparametrisation). The
room frequencies of `window a b` in the tails world, `(a/(a+b), b/(a+b))`, are `errorsQ ε true`
with `ε = (a - b)/(a + b)`. Armstrong aggregates by density, which on the error-free world gives
`a = b`, i.e. `ε = 0`, uniquely; windows with `a ≠ b` split galaxies and are not density
aggregations. -/
theorem errorsQ_window {a b : ℕ} (h : 0 < a + b) :
    errorsQ (((a : ℝ) - b) / (a + b)) true = ![(a : ℝ) / (a + b), (b : ℝ) / (a + b)]
```

```lean
/-- **D-SIA on Infinite Sleeping Beauty with room-1 frequency `(1 + ε)/2` lies in
`[1/2, 2/3]`**: tails gets `2/(3 + ε²)` (`DSIA.dsiaPost_errors`), at least `1/2` and at most
`2/3`, with `2/3` exactly at `ε = 0`. Armstrong's density aggregation of the error-free world is
`ε = 0`; values below `2/3` arise only from genuine errors or from non-density windows
(`errorsQ_window` with `a ≠ b`); the latter he excludes. C-SIA's window answers range over all of
`(1/2, 1)` for tails (`countPost_window`), again only for windows splitting galaxies. -/
theorem dsiaPost_errors_mem {ε : ℝ} (h : ε ^ 2 ≤ 1) :
    1 / 2 ≤ dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ∧
      dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ≤ 2 / 3 ∧
      (dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} = 2 / 3 ↔ ε = 0)
```

```lean
/-- A modal (most probable) type of `q`. -/
noncomputable def mode (q : A → ℝ) : A := (exists_max_image univ q univ_nonempty).choose
```

```lean
theorem le_mode (q : A → ℝ) (a : A) : q a ≤ q (mode q)
```

```lean
/-- Armstrong's `λ ⋆ q`: if the modal type has probability below `λ`, raise it to `λ` and scale
the others by `C = (1 - λ)/(1 - q(mode))`. -/
noncomputable def lamStar (lam : ℝ) (q : A → ℝ) : A → ℝ :=
  if lam ≤ q (mode q) then q
  else fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a
```

```lean
theorem simpson_eq_mode_add (f : A → ℝ) (m : A) :
    simpson f = f m ^ 2 + ∑ a ∈ univ.erase m, f a ^ 2
```

```lean
/-- `λ ⋆ q` is modally controlled: its modal value is at least `λ` (when `λ ≤ 1`... and in
fact whenever it changes `q`). -/
theorem lamStar_mode_ge (lam : ℝ) (q : A → ℝ) : lam ≤ lamStar lam q (mode q)
```

```lean
/-- `λ ⋆ q = q` once `λ` is below the modal probability: the approximation is eventually exact
in every world as `λ → 0`. -/
theorem lamStar_of_le {lam : ℝ} {q : A → ℝ} (h : lam ≤ q (mode q)) : lamStar lam q = q
```

```lean
theorem lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) :
    lamStar lam q = fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a
```

```lean
theorem sum_lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) (g : ℝ → ℝ) :
    ∑ a, g (lamStar lam q a) =
      g lam + ∑ a ∈ univ.erase (mode q), g ((1 - lam) / (1 - q (mode q)) * q a)
```

```lean
/-- `λ ⋆ q` is a probability distribution. -/
theorem lamStar_sum {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq1 : ∑ a, q a = 1) :
    ∑ a, lamStar lam q a = 1
```

```lean
/-- **`λ ⋆ q` approximates from below**: its D-SIA reweighting `1/(λ⋆q)²` never exceeds
`1/q²`, because `(λ⋆q)² ≥ q²`. -/
theorem simpson_le_lamStar {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) : simpson q ≤ simpson (lamStar lam q)
```

```lean
theorem mode_pos {q : A → ℝ} (hq1 : ∑ a, q a = 1) : 0 < q (mode q)
```

```lean
theorem simpson_pos {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) : 0 < simpson q
```

```lean
/-- D-SIA's weight of world `w` (world `w` has its own finite set of agent types `B w`):
prior `p w` times `1/q_w²`. -/
noncomputable def dsiaW (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (w : W) : ℝ≥0∞ :=
  p w * ENNReal.ofReal (simpson (q w))⁻¹
```

```lean
/-- D-SIA's posterior over countably many worlds, `Σ_{w ∈ E} p(w)/q_w² / Σ_w p(w)/q_w²`
(integrals against counting measure are sums, `lintegral_count`). -/
noncomputable def dsiaPostC (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, dsiaW p q w ∂Measure.count) / ∫⁻ w, dsiaW p q w ∂Measure.count
```

```lean
/-- **Modal control makes D-SIA well defined for every prior** (Armstrong): if every world has
a type of probability at least `λ > 0`, the total D-SIA weight is at most `1/λ²` times the
total prior. -/
theorem lintegral_dsiaW_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hmod : ∀ w, ∃ a, lam ≤ q w a) :
    ∫⁻ w, dsiaW p q w ∂Measure.count ≤ (∫⁻ w, p w ∂Measure.count) * ENNReal.ofReal (lam ^ 2)⁻¹
```

```lean
/-- The `λ ⋆ q` weights are below the D-SIA weights and eventually equal to them as `λ → 0`. -/
theorem dsiaW_lamStar_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) {lam : ℝ} (hl : lam ≤ 1) (w : W) :
    dsiaW p (fun w => lamStar lam (q w)) w ≤ dsiaW p q w
```

```lean
/-- **Armstrong's approximation from below.** Replace every `q_w` by `λ ⋆ q_w` (each stage is
modally controlled, so well defined by `lintegral_dsiaW_le`) and let `λ → 0⁺`. If D-SIA is
well defined for the original `q` (finite nonzero total), the approximations converge to it. -/
theorem tendsto_dsiaPostC_lamStar {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hfin : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ ∞)
    (hpos : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ 0) (E : Set W) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0)
      (𝓝 (dsiaPostC p q E))
```

```lean
/-- **When D-SIA itself diverges, the approximations do not converge to a distribution**:
every set of worlds with finite D-SIA weight loses all its probability as `λ → 0⁺`. -/
theorem tendsto_dsiaPostC_lamStar_zero {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hinf : ∫⁻ w, dsiaW p q w ∂Measure.count = ∞) {E : Set W}
    (hE : ∫⁻ w in E, dsiaW p q w ∂Measure.count ≠ ∞) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0) (𝓝 0)
```

```lean
/-- **Armstrong's divergent example defeats D-SIA too** (he says so: uniform `q_w` is C-SIA).
World `m` (prior `2⁻ᵐ`) has `4ᵐ` equiprobable types, so its D-SIA weight is `2ᵐ`; the total
is infinite, and the modally controlled approximations `λ ⋆ q` lose every world's probability
as `λ → 0⁺`. This is the non-vacuity instance for `tendsto_dsiaPostC_lamStar_zero`. -/
theorem dsia_fourPow :
    ∫⁻ m, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
        ∂Measure.count = ∞ ∧
      ∀ m₀ : ℕ, Tendsto (fun lam => dsiaPostC (fun m : ℕ => 2⁻¹ ^ m)
        (fun m => lamStar lam (unif (univ : Finset (Fin (4 ^ m))))) {m₀}) (𝓝[>] 0) (𝓝 0)
```

```lean
/-- `P_L`-weight of "world in `E`, output stream begins with `h`" for a bridge over countably
many candidate observers (`General.joint` with a sum over all observers). -/
noncomputable def tjoint (μ : Measure W) (b : General.Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑' o, b.sel w o * K o h ∂μ
```

```lean
theorem tjoint_eq_joint [Fintype O] (μ : Measure W) (b : General.Bridge W O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) : tjoint μ b K h E = General.joint μ b K h E
```

```lean
/-- **No population, finite or infinite, gives a world more than its prior.** A bridge is a set
of programs reading the world, so its weights on the observers of one world obey Kraft's
inequality, `∑ₒ sel w o ≤ 1`; with life weights at most `1` the `P_L`-weight of any event is at
most its prior. This is an upper bound only; it does not make population irrelevant
(`sharedAddr_post`). -/
theorem tjoint_le (μ : Measure W) (b : General.Bridge W O) (hb : ∀ w, ∑' o, b.sel w o ≤ 1)
    (K : O → H → ℝ≥0∞) (h : H) (hK : ∀ o, K o h ≤ 1) (E : Set W) : tjoint μ b K h E ≤ μ E
```

```lean
/-- The world copied once for each index `i : I` (`I` finite or countably infinite), with a
code of weight `c i` for the copy index. -/
noncomputable def copied {I : Type*} (c : I → ℝ≥0∞) (b : General.Bridge W O) :
    General.Bridge W (I × O) :=
  ⟨fun w io => c io.1 * b.sel w io.2⟩
```

```lean
/-- **Copies cash out only through observations.** If copy `i`'s observers live `K i`, the
copied world's weight is the code-weighted average of the single world's weights: the
population enters only through what the copies observe. -/
theorem tjoint_copied {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    (c : I → ℝ≥0∞) (b : General.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : I → O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.1 io.2) h E = ∑' i, c i * tjoint μ b (K i) h E
```

```lean
/-- **Complete copy codes give the single world's weight (census by construction)**, when
the copies observe alike: with any complete code for the copy index (`∑ c = 1`; e.g. `1/n` for
`n` copies, `2^{-(i+1)}` for infinitely many) the weight equals the single world's, for every
event and history. This is `tjoint_copied` with `∑ c = 1`; it is assumed through the code, not
derived from Kraft (`sharedAddr_post`). -/
theorem tjoint_copied_same {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    {c : I → ℝ≥0∞} (hc : ∑' i, c i = 1) (b : General.Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.2) h E = tjoint μ b K h E
```

```lean
/-- A complete code for infinitely many copies: `2^{-(i+1)}`. -/
theorem tsum_halves : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1
```

```lean
/-- **SIA's bridge is not a program**: weight `1` on every one of infinitely many copies breaks
Kraft's inequality and gives the copied world infinite weight whenever the single world has
positive weight. -/
theorem tjoint_copied_one_eq_top {I : Type*} [Countable I] [Infinite I] [Countable O]
    (μ : Measure W) (b : General.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) (hpos : tjoint μ b K h E ≠ 0) :
    tjoint μ (copied (fun _ : I => 1) b) (fun io => K io.2) h E = ∞
```

```lean
/-- One prefix code for observer addresses (address `o` costs `o + 1` bits), shared by both
worlds. World `false` has one observer (address `0`), world `true` infinitely many. -/
noncomputable def sharedAddr : General.Bridge Bool ℕ :=
  ⟨fun w o => if w = true ∨ o = 0 then 2⁻¹ ^ (o + 1) else 0⟩
```

```lean
theorem tsum_sharedAddr_true : ∑' o, sharedAddr.sel true o = 1
```

```lean
theorem tsum_sharedAddr_false : ∑' o, sharedAddr.sel false o = 2⁻¹
```

```lean
/-- `sharedAddr` obeys Kraft's inequality in every world (`tjoint_le`'s hypothesis). -/
theorem tsum_sharedAddr_le_one (w : Bool) : ∑' o, sharedAddr.sel w o ≤ 1
```

```lean
/-- **Kraft does not make population irrelevant**: with all observers observing alike and equal
priors, the shared address code gives the infinite world weight `1` and the one-observer world
`1/2`, so the infinite world has posterior `2/3`. -/
theorem sharedAddr_post :
    tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} = 1 ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} /
        (tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} +
          tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false}) = 2 / 3
```


## `SOA/InfoCriterion.lean`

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
/-- The model of `SOA/FourWorld.lean` is the `(C, G)`-marginal of `mass`: `weight` sums `mass` over the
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
theorem tailsBlind_slot : TailsBlind slot := fun _ => rfl
```

```lean
theorem tailsBlind_census : TailsBlind census := fun _ => rfl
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
theorem gIrrelevant_slot_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
    (hK0 : ∑ x, ∑ s, K x s ≠ 0) : GIrrelevant slot K .T
```

```lean
/-- **Reading 1 holds for the halfer bridge too.** -/
theorem gIrrelevant_census_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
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
theorem labelPost_tracking : labelPost tracking = 1 / 2
```

```lean
/-- **Reading 1 is not bridge-independent.** Under `tracking`, `G` is relevant given tails.
So "the tails world does not depend on `G`" does not make `G` irrelevant to the agent under
every bridge; it does under every `G`-blind bridge. -/
theorem not_gIrrelevant_tracking_tails (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s)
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
/-- **Read per problem, the criterion matches Stuart.** Beauty, with "A/B" the agent's identity
(the world model `tracking`, in which `X = G`): `A/B` is relevant given tails and the answer is
`1/2`. The Sailor's Child, with "A/B" the port order (`slot`): irrelevant given tails, answer
`1/3`. -/
theorem criterion_per_problem (K : Side → Hist → ℚ) (hK : ∀ x s, 0 ≤ K x s) {s s' : Hist}
    (hs : K .A s ≠ 0) (hs' : K .B s' ≠ 0) (hK0 : ∑ x, ∑ s, K x s ≠ 0)
    (hpos : ∑ g, ∑ y, mass tracking K (.T, g, y) ≠ 0) :
    (¬ GIrrelevant tracking K .T ∧ labelPost tracking = 1 / 2) ∧
      (GIrrelevant slot K .T ∧ labelPost slot = 1 / 3)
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
location uncertain, and the posteriors on heads coincide (`SOA.post_eq_post_of_A_history`). Stuart's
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
theorem labelPost_eq_existMass_div (b : Bridge) (hs : b.Symmetric) :
    labelPost b = existMass b .H / (existMass b .H + existMass b .T)
```

```lean
/-- **The halfer bridges are exactly those for which existence says nothing about the coin.** -/
theorem labelPost_eq_half_iff_existMass_eq (b : Bridge) (hs : b.Symmetric)
    (hpos : 0 < existMass b .H + existMass b .T) :
    labelPost b = 1 / 2 ↔ existMass b .H = existMass b .T
```

```lean
theorem existMass_census_heads : existMass census .H = existMass census .T
```

```lean
theorem existMass_slot_tails : existMass slot .T = 2 * existMass slot .H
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
  `joint_globalCensus_ne_example` shows that it differs otherwise (§3.1.2).
* `copiedCensus_eq`, `joint_copiedCensus`: a census over all copies of a copied-parallel world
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
theorem joint_dirac_unit (b : Bridge Unit (V × O)) (K' : V × O → H → ℝ≥0∞) (h : H) :
    joint (Measure.dirac ()) b K' h Set.univ = ∑ v, ∑ o, b.sel () (v, o) * K' (v, o) h
```

```lean
/-- **Footnote 4xo6p3x6kky.** The multiverse with the region-address bridge gives every history
and every region event exactly the single-universe weight. -/
theorem joint_multiverseBridge (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
    (S : Set V) :
    joint (Measure.dirac ()) (multiverseBridge μ b) (regionKernel K S) h Set.univ =
      joint μ b K h S
```

```lean
/-- Hence the posterior on regions is the single-universe posterior on worlds. -/
theorem post_multiverseBridge (μ : Measure V) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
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
/-- **SIA's factor `Ω`.** Without paying for the address, the multiverse gets `Ω` times the
single-universe weight. -/
theorem joint_freeMultiverseBridge [Nonempty V] (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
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
theorem joint_copiedBridge (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (b : Bridge V O)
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
theorem joint_freeCopiedBridge (μ : Measure V) (n : ℕ) (b : Bridge V O) (K : O → H → ℝ≥0∞) (h : H)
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
theorem joint_globalCensus_ne_example :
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
theorem joint_copiedCensus (μ : Measure V) {n : ℕ} (hn : n ≠ 0) (R : V → Finset O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set V) :
    joint μ (copiedCensus n R) (copyKernel n K) h E = joint μ (censusBridge R) K h E
```


## `SOA/Papers/Armstrong/DSIA.lean`

```lean
/-- The Simpson index `q² = ∑ₐ q(a)²`, the expected probability of the agent type. -/
def simpson {A : Type*} [Fintype A] (q : A → ℝ) : ℝ :=
  ∑ a, q a ^ 2
```

```lean
/-- D-SIA's posterior over worlds: `p(w)` reweighted to `p(w)/q_w²` and normalised. -/
noncomputable def dsiaPost {W A : Type*} [Fintype W] [Fintype A] (p : W → ℝ) (q : W → A → ℝ)
    (E : Finset W) : ℝ :=
  (∑ w ∈ E, p w / simpson (q w)) / ∑ w, p w / simpson (q w)
```

```lean
/-- The uniform distribution on a nonempty finite set of types `S`. -/
noncomputable def unif {A : Type*} (S : Finset A) [DecidableEq A] : A → ℝ :=
  fun a => if a ∈ S then 1 / S.card else 0
```

```lean
theorem simpson_uniform {A : Type*} [Fintype A] [DecidableEq A] {S : Finset A}
    (hS : S.Nonempty) : simpson (unif S) = 1 / S.card
```

```lean
/-- **Uniform `q_w` gives C-SIA**: D-SIA weighs world `w` by `p(w) · n_w`. -/
theorem dsiaPost_uniform {W A : Type*} [Fintype W] [Fintype A] [DecidableEq A] (p : W → ℝ)
    (S : W → Finset A) (hS : ∀ w, (S w).Nonempty) (E : Finset W) :
    dsiaPost p (fun w => unif (S w)) E =
      (∑ w ∈ E, p w * (S w).card) / ∑ w, p w * (S w).card
```

```lean
/-- `(q × r)² = q² r²`. -/
theorem simpson_prod {A B : Type*} [Fintype A] [Fintype B] (q : A → ℝ) (r : B → ℝ) :
    simpson (fun x : A × B => q x.1 * r x.2) = simpson q * simpson r
```

```lean
/-- **Even refinements change nothing**: splitting every agent type of every world by the same
distribution `r` leaves D-SIA's posterior unchanged. -/
theorem dsiaPost_refine {W A B : Type*} [Fintype W] [Fintype A] [Fintype B] (p : W → ℝ)
    (q : W → A → ℝ) (r : B → ℝ) (hr : simpson r ≠ 0) (E : Finset W) :
    dsiaPost p (fun w (x : A × B) => q w x.1 * r x.2) E = dsiaPost p q E
```

```lean
/-- `q(O)`: the probability of the types that observe `O`. -/
def qObs (o : Ω) : ℝ := ∑ a, if obs a = o then q a else 0
```

```lean
/-- `q²_O = ∑_{a observes O} q(a)²`. -/
def simpsonObs (o : Ω) : ℝ := ∑ a, if obs a = o then q a ^ 2 else 0
```

```lean
/-- The conditional distribution `q | O`. -/
noncomputable def condObs (o : Ω) : A → ℝ := fun a => if obs a = o then q a / qObs q obs o else 0
```

```lean
/-- Armstrong's ratio of early-anchor to late-anchor weight,
`D(O) = q(O) (q|O)² / q²`. -/
noncomputable def anchorRatio (o : Ω) : ℝ :=
  qObs q obs o * simpson (condObs q obs o) / simpson q
```

```lean
theorem simpson_condObs (o : Ω) :
    simpson (condObs q obs o) = simpsonObs q obs o / qObs q obs o ^ 2
```

```lean
theorem sum_simpsonObs : ∑ o, simpsonObs q obs o = simpson q
```

```lean
theorem simpsonObs_eq_zero_of_qObs {o : Ω} (hq : ∀ a, 0 ≤ q a) (h0 : qObs q obs o = 0) :
    simpsonObs q obs o = 0
```

```lean
/-- **`E_q[D] = 1`** (Armstrong's footnote "ratioproof"): with `D(O)` the ratio of early-anchor
weight to late-anchor weight, `∑_O q(O) D(O) = 1`. Delaying the anchor multiplies the weight by
`1/D(O)`, whose expectation is not `1` in general (`sum_qObs_mul_inv_anchorRatio_example`). -/
theorem sum_qObs_mul_anchorRatio (hq : ∀ a, 0 ≤ q a) (hs : simpson q ≠ 0) :
    ∑ o, qObs q obs o * anchorRatio q obs o = 1
```

```lean
/-- **For uniform `q` (C-SIA) the anchor ratio is identically `1`** on every observation some
type makes. -/
theorem anchorRatio_uniform [DecidableEq A] {S : Finset A} (hS : S.Nonempty) (o : Ω)
    (ho : qObs (unif S) obs o ≠ 0) : anchorRatio (unif S) obs o = 1
```

```lean
/-- **The anchor ratio is not identically `1`**: `q = (1/2, 1/4, 1/4)` with the first type
observing `O₁` and the others `O₂` gives `D(O₁) = 4/3`. So D-SIA's answer depends on the anchor
(`E_q[D] = 1`, but the expected weight is not preserved:
`sum_qObs_mul_inv_anchorRatio_example`). -/
theorem anchorRatio_example :
    anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] false = 4 / 3
```

```lean
/-- `D(O₂) = 2/3` in the same example. -/
theorem anchorRatio_example_true :
    anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] true = 2 / 3
```

```lean
/-- **Delaying the anchor changes the expected weight** (Fable audit, 2026-11-30): delaying
multiplies the weight by `1/D(O)`, and for `q = (1/2, 1/4, 1/4)` its expectation under `q` is
`9/8`, not `1`. -/
theorem sum_qObs_mul_inv_anchorRatio_example :
    ∑ o : Bool, qObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o *
      (anchorRatio ![1 / 2, 1 / 4, 1 / 4] ![false, true, true] o)⁻¹ = 9 / 8
```

```lean
/-- **The world's total weight depends on the anchor** (Fable audit, 2026-11-30): for
`q = (1/2, 1/4, 1/4)`, the early-anchor weight summed over observations is `1/q² = 8/3`, the
late-anchor weight `∑_O 1/(q|O)²` is `3`. -/
theorem anchor_total_weights_example :
    (∑ o : Bool, qObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o /
        simpson ![(1 : ℝ) / 2, 1 / 4, 1 / 4]) = 8 / 3 ∧
      (∑ o : Bool, (simpson (condObs ![(1 : ℝ) / 2, 1 / 4, 1 / 4] ![false, true, true] o))⁻¹)
        = 3
```

```lean
/-- **`λ`-modal control**: if some type has probability at least `λ ≥ 0`, then `q² ≥ λ²`, so the
reweighting `1/q²` is at most `1/λ²`. -/
theorem sq_le_simpson_of_le {A : Type*} [Fintype A] (q : A → ℝ) {lam : ℝ} (hl : 0 ≤ lam)
    {a : A} (ha : lam ≤ q a) : lam ^ 2 ≤ simpson q
```

```lean
/-- **`1/q²` is finite with infinitely many agent types**: for any probability distribution over
a countable set of types, `q² = ∑' q(a)²` is summable, positive, and at most `1`. -/
theorem simpson_tsum_pos {A : Type*} (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : Summable q)
    (h1 : ∑' a, q a = 1) : Summable (fun a => q a ^ 2) ∧ 0 < ∑' a, q a ^ 2
```

```lean
theorem simpson_tsum_le_one {A : Type*} (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : Summable q)
    (h1 : ∑' a, q a = 1) : ∑' a, q a ^ 2 ≤ 1
```

```lean
/-- **C-SIA's divergent reweighting** (post III, problem 1): world `n ≥ 1` with prior `2⁻ⁿ`
and `4ⁿ` copies gets SIA weight `2⁻ⁿ · 4ⁿ = 2ⁿ`, which is not summable, though the prior is. -/
theorem not_summable_csia_divergent :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) ∧ ¬ Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n * 4 ^ n)
```

```lean
/-- Galaxy-density type distributions in Infinite Sleeping Beauty with errors. World `true` is
tails: room 1 with `1/2 + ε/2` (a fraction `ε` of galaxies are erroneous and have only room 1),
room 2 with `1/2 - ε/2`. World `false` is heads: everyone in room 1. -/
noncomputable def errorsQ (ε : ℝ) (w : Bool) : Fin 2 → ℝ :=
  if w then ![1 / 2 + ε / 2, 1 / 2 - ε / 2] else ![1, 0]
```

```lean
/-- **Infinite Sleeping Beauty with errors**: with a fair coin, D-SIA gives tails exactly
`2/(3 + ε²)`; `ε = 0` is the error-free `2/3`. -/
theorem dsiaPost_errors (ε : ℝ) :
    dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} = 2 / (3 + ε ^ 2)
```

```lean
/-- Armstrong's numbers for `ε = 10⁻¹²`: tails is within `10⁻²⁷` of `2/3 - 2.222 × 10⁻²⁵`. -/
theorem dsiaPost_errors_trillion :
    |dsiaPost (fun _ => 1 / 2) (errorsQ (1 / 10 ^ 12)) {true} - (2 / 3 - 2.222e-25)| < 1e-27
```


## `SOA/Papers/Armstrong/Impossibility.lean`

```lean
theorem

S. Armstrong, *Simplifying the anthropic impossibility result* (LessWrong, 2026-08-08,
`source/armstrong/mi5YYtsdbioHEYxiY.md`), with the claims of his series it rests on: *I.
Anthropic reasoning without duplicates is just standard Bayesian updating*
(`wYgZnEQicfCGuEEC7.md`) and *II. Anthropic reasoning with duplication is not consistent with the
usual probability properties* (`GR3TqJebMsiLQBqjv.md`).
```

```lean
/-- A deterministic anthropic setup. Worlds `W` with a positive prior; in world `w` the agents
`present w` live to the end of the experiment, agent `o` with complete history `life w o`; and
`count w h` is the number of agent-stages in `w` whose history (so far) is exactly `h`.

`count` is separate data because duplication makes it so: in the tails world of Duplicate
Sleeping Beauty there are two complete lives, but only one agent on Sunday. It has to agree with
the lives on which histories occur at all (`coherent`). -/
structure Setup (W O α : Type*) [Fintype W] where
  /-- The prior over worlds. -/
  prior : W → ℝ
  /-- Every world is possible (Armstrong: otherwise remove it). -/
  prior_pos : ∀ w, 0 < prior w
  /-- The prior is a probability. -/
  sum_prior : ∑ w, prior w = 1
  /-- The agents whose lives make up world `w`. -/
  present : W → Finset O
  /-- The complete history of agent `o` in world `w`. -/
  life : W → O → List α
  /-- The number of agent-stages in `w` with history exactly `h`. -/
  count : W → List α → ℕ
  /-- Some agent-stage has history `h` iff some life passes through `h`. -/
  coherent : ∀ w h, 0 < count w h ↔ ∃ o ∈ present w, h <+: life w o
```

```lean
/-- Armstrong's non-anthropic situation: in every world at most one agent has history `h`. -/
def NonAnthropic (h : List α) : Prop :=
  ∀ w, S.count w h ≤ 1
```

```lean
/-- Some world contains an agent with history `h`. -/
def Possible (h : List α) : Prop :=
  ∃ w, 0 < S.count w h
```

```lean
/-- `P(h | w)` for a deterministic world: `1` if an agent with history `h` exists, else `0`. -/
def occurs (w : W) (h : List α) : ℝ :=
  if 0 < S.count w h then 1 else 0
```

```lean
/-- `∑_w P(h | w) p(w)`, the normaliser of the Bayes update on `h`. -/
def evidence (h : List α) : ℝ :=
  ∑ w, S.prior w * S.occurs w h
```

```lean
/-- The Simple Bayes posterior `P(E | h) = ∑_{w ∈ E} P(h | w) p(w) / ∑_w P(h | w) p(w)`. -/
noncomputable def bayes (E : Finset W) (h : List α) : ℝ :=
  (∑ w ∈ E, S.prior w * S.occurs w h) / S.evidence h
```

```lean
/-- SIA: weight each world by the number of agent-stages with history `h`. -/
noncomputable def sia (E : Finset W) (h : List α) : ℝ :=
  (∑ w ∈ E, S.prior w * S.count w h) / ∑ w, S.prior w * S.count w h
```

```lean
/-- `F` is a family of mutually exclusive histories (none is a prefix of another) that is
exhaustive on the worlds `E`: every complete life in a world of `E` passes through a member.
Armstrong: "every history ends with Sleeping Beauty observing her room" (exhaustive), "every
Sleeping Beauty will only observe her own room" (exclusive). -/
def IsPartitionOn (E : Finset W) (F : Finset (List α)) : Prop :=
  (∀ f ∈ F, ∀ g ∈ F, f <+: g → f = g) ∧ ∀ w ∈ E, ∀ o ∈ S.present w, ∃ f ∈ F, f <+: S.life w o
```

```lean
/-- No duplication: the agent-stages with history `h` are exactly the lives through `h`. -/
def NoDuplication [DecidableEq α] : Prop :=
  ∀ w h, S.count w h = ((S.present w).filter fun o => h <+: S.life w o).card
```

```lean
theorem IsPartitionOn.mono {E E' : Finset W} {F : Finset (List α)} (hF : S.IsPartitionOn E F)
    (hE : E' ⊆ E) : S.IsPartitionOn E' F
```

```lean
theorem occurs_nonneg (w : W) (h : List α) : 0 ≤ S.occurs w h
```

```lean
theorem occurs_eq_one {w : W} {h : List α} (hc : 0 < S.count w h) : S.occurs w h = 1
```

```lean
theorem evidence_pos {h : List α} (hp : S.Possible h) : 0 < S.evidence h
```

```lean
/-- On a non-anthropic history the count is the occurrence indicator. -/
theorem count_eq_occurs {h : List α} (hna : S.NonAnthropic h) (w : W) :
    (S.count w h : ℝ) = S.occurs w h
```

```lean
/-- **Post I, the one-line equivalence: in a non-anthropic situation SIA is Simple Bayes.**
(Armstrong, post I: "in situations without duplicates: SIA and standard Bayesian updating are
the same thing.") -/
theorem sia_eq_bayes {h : List α} (hna : S.NonAnthropic h) (E : Finset W) :
    S.sia E h = S.bayes E h
```

```lean
/-- An anthropic probability theory: `Q E h` is the probability that the world lies in `E` and
that *I* have (at some time) the history `h`. `Q h := Q univ h`, `Q E := Q E []`, and
`Q(A | B) := Q(A, B) / Q(B)`, as in Armstrong. -/
abbrev Theory (W α : Type*) := Finset W → List α → ℝ
```

```lean
/-- **Desideratum 1, Simple Bayes**: on a possible non-anthropic history `h`,
`Q(E | h) = P(E | h)`. Written as `Q(E, h) = P(E | h) · Q(h)`, which is the same statement when
`Q(h) ≠ 0` (`simpleBayesAt_iff`) and avoids reading `0 / 0 = 0` as a constraint when
`Q(h) = 0`; whether `Q(h) = 0` is allowed is desideratum 2's business. -/
def SimpleBayes (S : Setup W O α) (Q : Theory W α) : Prop :=
  ∀ h, S.NonAnthropic h → S.Possible h → ∀ E, Q E h = S.bayes E h * Q univ h
```

```lean
/-- **Desideratum 2, regularity**: `Q(A) = 0` only if `A` is impossible. -/
def Regular (S : Setup W O α) (Q : Theory W α) : Prop :=
  ∀ E h, (∃ w ∈ E, 0 < S.count w h) → Q E h ≠ 0
```

```lean
/-- **Desideratum 3, the law of total probability** for mutually exclusive and exhaustive
alternatives: worlds (`Q(A) + Q(B) = 1` and `Q(A, C) + Q(B, C) = Q(C)` for disjoint world
events) and histories (`∑_{f ∈ F} Q(E, f) = Q(E)` for a family `F` exclusive and exhaustive on
`E`). With `E = univ` the latter gives `∑_{f ∈ F} Q(f) = 1`. -/
def TotalProbability [DecidableEq W] (S : Setup W O α) (Q : Theory W α) : Prop :=
  Q univ [] = 1 ∧ (∀ E F h, Disjoint E F → Q (E ∪ F) h = Q E h + Q F h) ∧
    ∀ E F, S.IsPartitionOn E F → ∑ f ∈ F, Q E f = Q E []
```

```lean
/-- Armstrong's three conditions together. -/
def Desiderata [DecidableEq W] (S : Setup W O α) (Q : Theory W α) : Prop :=
  SimpleBayes S Q ∧ Regular S Q ∧ TotalProbability S Q
```

```lean
theorem simpleBayesAt_iff {S : Setup W O α} {Q : Theory W α} {h : List α} {E : Finset W}
    (hQ : Q univ h ≠ 0) : Q E h = S.bayes E h * Q univ h ↔ Q E h / Q univ h = S.bayes E h
```

```lean
theorem bayes_singleton_of_count_eq_one {g : List α} (hg : ∀ w, S.count w g = 1) (w : W) :
    S.bayes {w} g = S.prior w
```

```lean
/-- **The obstruction behind the impossibility theorem.** Let `g` be a history every world
has exactly one agent with, through which every life passes (Sunday), and `F` a family of
possible, non-anthropic histories, exclusive and exhaustive (the room labels). If `Q` satisfies
Simple Bayes and the law of total probability, then the *anthropic multipliers*
`x f = Q(f) / P(f)` solve, in every world `w`, the linear equation
`∑_{f ∈ F, f occurs in w} x f = 1`.

Without duplication every world contains exactly one `f`, and `x = 1` solves the system. With
duplication a world containing two of the `f` forces a relation between their multipliers. -/
theorem sum_occurs_mul_multiplier_eq_one [DecidableEq W] (hSB : SimpleBayes S Q)
    (hTP : TotalProbability S Q)
    {g : List α} (hg : ∀ w, S.count w g = 1) (hgF : S.IsPartitionOn univ {g})
    {F : Finset (List α)} (hF : S.IsPartitionOn univ F) (hFna : ∀ f ∈ F, S.NonAnthropic f)
    (hFp : ∀ f ∈ F, S.Possible f) (w : W) :
    ∑ f ∈ F, S.occurs w f * (Q univ f / S.evidence f) = 1
```

```lean
/-- The theory with unnormalised weights `g`: `Q(E, h) = ∑_{w ∈ E} g w h / ∑_w g w []`. -/
noncomputable def Theory.ofWeights (g : W → List α → ℝ) : Theory W α :=
  fun E h => (∑ w ∈ E, g w h) / ∑ w, g w []
```

```lean
/-- **Simple Bayes for a weight theory**: it suffices that on each possible non-anthropic `h`
the weight is proportional to `p(w) P(h | w)`, with one constant for all worlds. -/
theorem simpleBayes_ofWeights
    (hprop : ∀ h, S.NonAnthropic h → S.Possible h →
      ∃ κ, ∀ w, g w h = κ * (S.prior w * S.occurs w h)) :
    SimpleBayes S (Theory.ofWeights g)
```

```lean
/-- **A weight theory that is positive on what occurs is regular.** -/
theorem regular_ofWeights (hnn : ∀ w h, 0 ≤ g w h) (hpos : ∀ w h, 0 < S.count w h → 0 < g w h)
    (hne : ∃ w, 0 < S.count w []) : Regular S (Theory.ofWeights g)
```

```lean
/-- **A weight theory that loses nothing across partitions satisfies total probability.** -/
theorem totalProbability_ofWeights [DecidableEq W] (hZ : ∑ w, g w [] ≠ 0)
    (hpart : ∀ E F, S.IsPartitionOn E F → ∀ w ∈ E, ∑ f ∈ F, g w f = g w []) :
    TotalProbability S (Theory.ofWeights g)
```

```lean
/-- The conditional `Q(E | h)` of a weight theory is the ratio of the weights. -/
theorem ofWeights_div (hZ : ∑ w, g w [] ≠ 0) (E : Finset W) (h : List α) :
    Theory.ofWeights g E h / Theory.ofWeights g univ h = (∑ w ∈ E, g w h) / ∑ w, g w h
```

```lean
/-- The weight `a` puts on the lives of world `w` that pass through `h`. -/
def through (S : Setup W O α) (a : W → O → ℝ) (w : W) (h : List α) : ℝ :=
  ∑ o ∈ S.present w, if h <+: S.life w o then a w o else 0
```

```lean
/-- The theory that weighs each complete life `(w, o)` by `a w o`: `Q(E, h)` is the normalised
weight of the lives in `E`-worlds that pass through `h`. -/
noncomputable def streamTheory (S : Setup W O α) (a : W → O → ℝ) : Theory W α :=
  Theory.ofWeights (S.through a)
```

```lean
theorem through_nil (a : W → O → ℝ) (w : W) : S.through a w [] = ∑ o ∈ S.present w, a w o
```

```lean
/-- A life passes through exactly one member of a partition. -/
theorem sum_ite_prefix_of_isPartitionOn {E : Finset W} {F : Finset (List α)}
    (hF : S.IsPartitionOn E F) {w : W} (hw : w ∈ E) {o : O} (ho : o ∈ S.present w) (x : ℝ) :
    ∑ f ∈ F, (if f <+: S.life w o then x else 0) = x
```

```lean
theorem sum_through_of_isPartitionOn {E : Finset W} {F : Finset (List α)}
    (hF : S.IsPartitionOn E F) (a : W → O → ℝ) {w : W} (hw : w ∈ E) :
    ∑ f ∈ F, S.through a w f = S.through a w []
```

```lean
/-- **Every stream theory satisfies the law of total probability.** -/
theorem totalProbability_streamTheory [DecidableEq W] (a : W → O → ℝ)
    (hZ : ∑ w, S.through a w [] ≠ 0) :
    TotalProbability S (S.streamTheory a)
```

```lean
theorem through_pos {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    {w : W} {h : List α} (hc : 0 < S.count w h) : 0 < S.through a w h
```

```lean
theorem through_nonneg {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o) (w : W)
    (h : List α) : 0 ≤ S.through a w h
```

```lean
/-- **A stream theory with positive weights is regular.** -/
theorem regular_streamTheory {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hne : ∃ w, (S.present w).Nonempty) : Regular S (S.streamTheory a)
```

```lean
/-- **Simple Bayes for a stream theory**: it suffices that on each possible non-anthropic `h`
the weight through `h` is proportional to `p(w) P(h | w)`, with one constant for all worlds. -/
theorem simpleBayes_streamTheory {a : W → O → ℝ}
    (hprop : ∀ h, S.NonAnthropic h → S.Possible h →
      ∃ κ, ∀ w, S.through a w h = κ * (S.prior w * S.occurs w h)) :
    SimpleBayes S (S.streamTheory a)
```

```lean
theorem sum_through_nil_pos {a : W → O → ℝ} (ha : ∀ w, ∀ o ∈ S.present w, 0 < a w o)
    (hne : ∃ w, (S.present w).Nonempty) : 0 < ∑ w, S.through a w []
```

```lean
/-- A setup in which there is a single agent until her history has length `d`, after which
every complete life is its own agent: a duplication after `d` observations. -/
def ofSplit (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w) (sum_prior : ∑ w, prior w = 1)
    (present : W → Finset O) (life : W → O → List α) (d : ℕ) : Setup W O α where
  prior := prior
  prior_pos := prior_pos
  sum_prior := sum_prior
  present := present
  life := life
  count w h := if h.length ≤ d then (if ∃ o ∈ present w, h <+: life w o then 1 else 0)
    else ((present w).filter fun o => h <+: life w o).card
  coherent w h := by
    split_ifs with h₁ h₂
    · simpa using h₂
    · simpa using h₂
    · rw [card_pos, filter_nonempty_iff]
```

```lean
/-- A setup without duplication: agent-stages are lives (`count` counts the lives through
`h`). Agents may still be created, die, or never exist. -/
def ofLives (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w) (sum_prior : ∑ w, prior w = 1)
    (present : W → Finset O) (life : W → O → List α) : Setup W O α where
  prior := prior
  prior_pos := prior_pos
  sum_prior := sum_prior
  present := present
  life := life
  count w h := ((present w).filter fun o => h <+: life w o).card
  coherent w h := by rw [card_pos, filter_nonempty_iff]
```

```lean
theorem noDuplication_ofLives (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) :
    (ofLives prior prior_pos sum_prior present life).NoDuplication := fun _ _ => rfl
```

```lean
/-- The outsider's probability (Armstrong's footnote: "`P_outsider` is estimating the
probability that the observation exists, while `Q` is Sleeping Beauty trying to estimate the
probability that **she** observes that history"): `P(an agent with history h exists, world in
E)`, unnormalised across histories. -/
def outsider (S : Setup W O α) : Theory W α :=
  fun E h => ∑ w ∈ E, S.prior w * S.occurs w h
```

```lean
theorem simpleBayes_outsider (S : Setup W O α) : SimpleBayes S (outsider S)
```

```lean
theorem regular_outsider (S : Setup W O α) : Regular S (outsider S)
```

```lean
/-- Heads: room `A` only; tails: both rooms. -/
def occupants : Coin → Finset Side
  | .H => {.A}
  | .T => univ
```

```lean
/-- **Duplicate Sleeping Beauty** in Armstrong's vocabulary. Fair coin; on heads she wakes in
room `A`; on tails she is duplicated after Sunday and a copy wakes in each room; on Tuesday
each learns her room. One agent up to Sunday's history, one per life afterwards. -/
noncomputable def setup : Setup Coin Side Obs :=
  Setup.ofSplit (W := Coin) (O := Side) (α := Obs) (fun _ => 1 / 2) (fun _ => by norm_num)
    (by rw [Coin.sum_eq]; norm_num)
    occupants (fun _ r => hTue r) 1
```

```lean
theorem prior_eq (c : Coin) : setup.prior c = 1 / 2 := rfl
```

```lean
theorem life_eq (c : Coin) (r : Side) : setup.life c r = hTue r := rfl
```

```lean
theorem present_eq (c : Coin) : setup.present c = occupants c := rfl
```

```lean
theorem occupants_H : occupants .H = {.A} := rfl
```

```lean
theorem occupants_T : occupants .T = univ := rfl
```

```lean
theorem hTue_prefix_hTue {r r' : Side} : hTue r <+: hTue r' ↔ r = r'
```

```lean
theorem count_hSun (c : Coin) : setup.count c hSun = 1
```

```lean
theorem count_nil (c : Coin) : setup.count c [] = 1
```

```lean
theorem count_hMon_H : setup.count .H hMon = 1
```

```lean
theorem count_hMon_T : setup.count .T hMon = 2
```

```lean
theorem count_hTue (c : Coin) (r : Side) :
    setup.count c (hTue r) = if r ∈ occupants c then 1 else 0
```

```lean
/-- The histories Armstrong marks as non-anthropic (green): Sunday and both Tuesday labels. -/
theorem nonAnthropic_hSun : setup.NonAnthropic hSun := fun c => (count_hSun c).le
```

```lean
theorem nonAnthropic_hTue (r : Side) : setup.NonAnthropic (hTue r) := fun c => by
  rw [count_hTue]; split_ifs <;> norm_num
```

```lean
/-- Monday is anthropic: two indistinguishable copies on tails. -/
theorem not_nonAnthropic_hMon : ¬ setup.NonAnthropic hMon := fun h => by
  have := h .T; rw [count_hMon_T] at this; omega
```

```lean
theorem possible_hTue (r : Side) : setup.Possible (hTue r)
```

```lean
/-- The prefixes of a Tuesday history. -/
theorem prefix_hTue_iff {h : List Obs} {r : Side} :
    h <+: hTue r ↔ h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue r
```

```lean
/-- Where a history occurs. -/
theorem count_pos_iff {c : Coin} {h : List Obs} :
    0 < setup.count c h ↔
      h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue .A ∨ (c = .T ∧ h = hTue .B)
```

```lean
/-- Every possible history is a prefix of a life. -/
theorem possible_iff {h : List Obs} :
    setup.Possible h ↔ h = [] ∨ h = hSun ∨ h = hMon ∨ h = hTue .A ∨ h = hTue .B
```

```lean
theorem isPartitionOn_hSun (E : Finset Coin) : setup.IsPartitionOn E {hSun}
```

```lean
theorem isPartitionOn_hMon (E : Finset Coin) : setup.IsPartitionOn E {hMon}
```

```lean
/-- The two room labels are mutually exclusive and exhaustive. -/
theorem isPartitionOn_rooms (E : Finset Coin) :
    setup.IsPartitionOn E {hTue .A, hTue .B}
```

```lean
theorem occurs_hTue (c : Coin) (r : Side) :
    setup.occurs c (hTue r) = if r ∈ occupants c then 1 else 0
```

```lean
theorem evidence_hTue_A : setup.evidence (hTue .A) = 1
```

```lean
theorem evidence_hTue_B : setup.evidence (hTue .B) = 1 / 2
```

```lean
/-- **What Simple Bayes and total probability force** (no regularity used): all of Tuesday's
probability goes to room `A`. Armstrong's `Q(h₁) + 2 Q(h₂) = 1 = Q(h₁) + Q(h₂)`. -/
theorem forced {Q : Theory Coin Obs} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) : Q univ (hTue .A) = 1 ∧ Q univ (hTue .B) = 0
```

```lean
/-- **Armstrong's anthropic impossibility theorem** ("Simplifying the anthropic impossibility
result", 2026): in Duplicate Sleeping Beauty no anthropic probability `Q` satisfies Simple Bayes
in non-anthropic situations, regularity, and the law of total probability. -/
theorem no_desiderata : ¬ ∃ Q : Theory Coin Obs, Desiderata setup Q
```

```lean
/-- Post II's intermediate values: Monday inherits Sunday's `1/2` (total probability over the
certain observation `wake`), and `Q(room A | awake) = 1`. -/
theorem monday_values {Q : Theory Coin Obs} (hSB : SimpleBayes setup Q)
    (hTP : TotalProbability setup Q) :
    Q {.H} hMon / Q univ hMon = 1 / 2 ∧ Q univ (hTue .A) / Q univ hMon = 1
```

```lean
theorem is not vacuous: dropping any one desideratum leaves a satisfiable pair. -/
```

```lean
/-- **Simple Bayes + regularity, without total probability**: the outsider's probabilities
`P(h₁) = 1`, `P(h₂) = 1/2` (Armstrong's footnote) sum to `3/2`. -/
theorem outsider_pair :
    SimpleBayes setup (outsider setup) ∧ Regular setup (outsider setup) ∧
      outsider setup univ (hTue .A) + outsider setup univ (hTue .B) = 3 / 2
```

```lean
theorem through_eq (a : Coin → Side → ℝ) (c : Coin) (h : List Obs) :
    setup.through a c h = ∑ r ∈ occupants c, if h <+: hTue r then a c r else 0 := rfl
```

```lean
/-- The theory that puts tails-Beauty in room `A` for sure. -/
noncomputable def roomA : Theory Coin Obs :=
  setup.streamTheory fun _ r => if r = .A then 1 / 2 else 0
```

```lean
/-- **Simple Bayes + total probability, without regularity**: `roomA` satisfies both and gives
`Q(h₂) = 0` to a possible history. -/
theorem roomA_pair :
    SimpleBayes setup roomA ∧ TotalProbability setup roomA ∧ roomA univ (hTue .B) = 0
```

```lean
theorem sia_hSun : setup.sia {.H} hSun = 1 / 2
```

```lean
theorem sia_hMon : setup.sia {.H} hMon = 1 / 3
```

```lean
/-- **SIA breaks the martingale from Sunday to Monday** (Armstrong: "SIA breaks the law of
total probability and the martingale from Sunday to Monday"): waking is certain, so any theory
with total probability has the same conditional on Sunday and on Monday, but SIA's are `1/2`
and `1/3`. No regularity is needed. -/
theorem no_theory_with_sia_conditionals :
    ¬ ∃ Q : Theory Coin Obs, TotalProbability setup Q ∧
      ∀ E, ∀ h ∈ [hSun, hMon], Q E h = setup.sia E h * Q univ h
```

```lean
/-- The history of a stage of `dup`. -/
def hist : Stage → List Obs
  | .sun => hSun
  | .mon _ => hMon
  | .tue r => hTue r
```

```lean
theorem stream_eq (c : Coin) (s : Stage) : stream dup dup.memory c s = hist s
```

```lean
theorem recall_eq (c : Coin) (s : Stage) : dup.recall c s = hist s := stream_eq c s
```

```lean
/-- The lives of the setup are the streams of the threads. -/
theorem life_eq_stream (c : Coin) (r : Side) :
    setup.life c r = stream dup dup.memory c (.tue r) := rfl
```

```lean
/-- The agents of the setup are the threads of the experiment. -/
theorem threads_eq (c : Coin) : threads dup dup.memory c = (occupants c).image Stage.tue
```

```lean
/-- **Armstrong's count is the number of stages that remember the history.** -/
theorem count_eq_stageCount (c : Coin) {h : List Obs} (hh : h ≠ []) :
    setup.count c h = stageCount dup c h
```

```lean
/-- **The setup's SIA is SIA over stages** (`Problems.sia`), at every nonempty history. -/
theorem sia_eq (E : Finset Coin) {h : List Obs} (hh : h ≠ []) :
    setup.sia E h = ((Problems.sia dup E h : ℚ) : ℝ)
```

```lean
/-- The theory of a bridge read on threads: `Q(E, h) ∝ rho E h`. -/
noncomputable def sureTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rho dup dup.memory b {c} h : ℚ) : ℝ)
```

```lean
/-- The stream weight of a single world is the weight through the lives of the setup. -/
theorem rho_singleton (b : Bridge Coin Stage) (c : Coin) (h : List Obs) :
    ((rho dup dup.memory b {c} h : ℚ) : ℝ) =
      setup.through (fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ)) c h
```

```lean
/-- **A sure-to-continue bridge is a stream theory of the setup**, with weight
`p(c) · b.sel c (tue r)` on the life of the copy in room `r`. -/
theorem sureTheory_eq_streamTheory (b : Bridge Coin Stage) :
    sureTheory b = setup.streamTheory fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ)
```

```lean
theorem sum_rho_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rho dup dup.memory b {c} h : ℚ) : ℝ) = ((rho dup dup.memory b E h : ℚ) : ℝ)
```

```lean
theorem sureWeight_pos :
    ∀ c, ∀ r ∈ setup.present c, 0 < setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ)
```

```lean
theorem sum_rho_nil_ne_zero : ∑ c, ((rho dup dup.memory b {c} [] : ℚ) : ℝ) ≠ 0
```

```lean
/-- **A sure-to-continue bridge satisfies total probability**: its weights are on complete
lives, and a life passes through exactly one member of a partition. -/
theorem totalProbability_sureTheory : TotalProbability setup (sureTheory b)
```

```lean
/-- **A sure-to-continue bridge with positive weights is regular.** -/
theorem regular_sureTheory : Regular setup (sureTheory b)
```

```lean
/-- **Every sure-to-continue bridge violates Simple Bayes** somewhere in Duplicate Sleeping
Beauty, whatever its (positive) weights; in particular every mixture of such bridges does
(`posOn_mix`). -/
theorem not_simpleBayes_sureTheory : ¬ SimpleBayes setup (sureTheory b) := fun h =>
  no_desiderata ⟨_, h, regular_sureTheory hb, totalProbability_sureTheory hb⟩
```

```lean
/-- The conditionals of `sureTheory` are the credences `cred` of `SOA/Problems`. -/
theorem sureTheory_div (E : Finset Coin) (h : List Obs) :
    sureTheory b E h / sureTheory b univ h = ((cred dup dup.memory b E h : ℚ) : ℝ)
```

```lean
/-- A mixture of bridges with positive thread weights has positive thread weights. -/
theorem posOn_mix {b b' : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hb' : b'.PosOn dup dup.memory) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    (Bridge.mix x y b b').PosOn dup dup.memory
```

```lean
theorem census_posOn : (census dup dup.memory).PosOn dup dup.memory := census_calibrated.1
```

```lean
theorem address_posOn : (address : Bridge Coin Stage).PosOn dup dup.memory
```

```lean
theorem bayes_H_hTue_A : setup.bayes {.H} (hTue .A) = 1 / 2
```

```lean
theorem bayes_H_hSun : setup.bayes {.H} hSun = 1 / 2
```

```lean
/-- **The census (SSA) breaks Simple Bayes on Tuesday**: after seeing room `A` it gives heads
`2/3`, where Simple Bayes gives `1/2`. (Armstrong: "SSA typically [...] breaks simple Bayes on
Tuesday (it is fully martingale consistent).") -/
theorem census_tuesday :
    sureTheory (census dup dup.memory) {.H} (hTue .A) /
        sureTheory (census dup dup.memory) univ (hTue .A) = 2 / 3 ∧
      setup.bayes {.H} (hTue .A) = 1 / 2
```

```lean
/-- **The census keeps Simple Bayes on Sunday**: `Q(H | h₀) = 1/2`. -/
theorem census_sunday :
    sureTheory (census dup dup.memory) {.H} hSun / sureTheory (census dup dup.memory) univ hSun
      = 1 / 2
```

```lean
/-- **Regularity + total probability, without Simple Bayes**: the census. -/
theorem census_pair :
    Regular setup (sureTheory (census dup dup.memory)) ∧
      TotalProbability setup (sureTheory (census dup dup.memory)) ∧
      ¬ SimpleBayes setup (sureTheory (census dup dup.memory))
```

```lean
/-- **The backward slot bridge breaks Simple Bayes on Sunday**: weight one on each complete
life gives the untossed fair coin `1/3`. (Armstrong: "SIA over full future histories breaks
simple Bayes on Sunday, giving `1/3` probability to Heads for a fair coin that is not yet
tossed".) After the label it agrees with Simple Bayes. -/
theorem address_sunday :
    sureTheory address {.H} hSun / sureTheory address univ hSun = 1 / 3 ∧
      setup.bayes {.H} hSun = 1 / 2 ∧
      sureTheory address {.H} (hTue .A) / sureTheory address univ (hTue .A) = 1 / 2
```

```lean
/-- The theory of a bridge that may stop at any stage: `Q(E, h) ∝ rhoAll E h`. -/
noncomputable def haltTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ)
```

```lean
theorem sum_rhoAll_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ) =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ)
```

```lean
/-- The value of `haltTheory`. -/
theorem haltTheory_apply (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    haltTheory b E h =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ) / ((rhoAll dup dup.memory b univ [] : ℚ) : ℝ)
```

```lean
/-- For a bridge that never stops the two readings agree. -/
theorem haltTheory_eq_sureTheory {b : Bridge Coin Stage} (hb : b.LeafOnly dup dup.memory) :
    haltTheory b = sureTheory b
```

```lean
theorem sum_stages_H (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .H, f s = f .sun + f (.mon .A) + f (.tue .A)
```

```lean
theorem sum_stages_T (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .T, f s =
      f .sun + f (.mon .A) + f (.mon .B) + f (.tue .A) + f (.tue .B)
```

```lean
/-- The total weight of a bridge that may stop. -/
theorem rhoAll_univ_nil (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ [] =
      1 / 2 * (b.sel .H .sun + b.sel .H (.mon .A) + b.sel .H (.tue .A)) +
      1 / 2 * (b.sel .T .sun + b.sel .T (.mon .A) + b.sel .T (.mon .B) + b.sel .T (.tue .A) +
        b.sel .T (.tue .B))
```

```lean
/-- The weight that reaches Tuesday. -/
theorem rhoAll_univ_hTue (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ (hTue .A) + rhoAll dup dup.memory b univ (hTue .B) =
      1 / 2 * b.sel .H (.tue .A) + 1 / 2 * (b.sel .T (.tue .A) + b.sel .T (.tue .B))
```

```lean
/-- **A bridge satisfies Armstrong's law of total probability iff it never stops.** For a
nonnegative bridge of Duplicate Sleeping Beauty with nonzero total weight: total probability
holds exactly when no weight is on a stage that is not the end of a life (Sunday's Beauty, or a
copy on Monday). The weight on such stages is the semimeasure defect of the stream weight, and
it is what `h₁`, `h₂` fail to exhaust.

This is the defect statement and close to definitional: weights on the nodes of a tree sum
over the leaves to the total iff no nonnegative weight sits on an inner node. The forward
direction uses the partition by the room labels only. It is proved for this experiment, not for
a general `Experiment`. -/
theorem totalProbability_haltTheory_iff {b : Bridge Coin Stage} (hn : b.Nonneg)
    (hZ : rhoAll dup dup.memory b univ [] ≠ 0) :
    TotalProbability setup (haltTheory b) ↔ b.LeafOnly dup dup.memory
```

```lean
/-- The forward slot bridge's weight on each world and history. -/
theorem rhoAll_forward :
    (rhoAll dup dup.memory forwardAddress {.H} [] = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} [] = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hSun = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} hSun = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hMon = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} hMon = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .A) = 1 / 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .B) = 0 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .B) = 1 / 2)
```

```lean
theorem rhoAll_nonneg {b : Bridge Coin Stage} (hb : b.Nonneg) (E : Finset Coin)
    (h : List Obs) : 0 ≤ rhoAll dup dup.memory b E h
```

```lean
theorem forward_nonneg : (forwardAddress : Bridge Coin Stage).Nonneg
```

```lean
theorem rhoAll_forward_univ_nil : rhoAll dup dup.memory forwardAddress univ [] = 2
```

```lean
/-- The forward slot bridge stops: on heads, the program for room `B` ends after Sunday. -/
theorem not_leafOnly_forward : ¬ (forwardAddress : Bridge Coin Stage).LeafOnly dup dup.memory
```

```lean
/-- **The forward slot bridge's probability of waking is `3/4`**, and its Tuesday histories
get `1/2` and `1/4`: a quarter of the weight ends on Sunday. -/
theorem haltTheory_forward_monday :
    haltTheory forwardAddress univ hSun = 1 ∧ haltTheory forwardAddress univ hMon = 3 / 4 ∧
      haltTheory forwardAddress univ (hTue .A) = 1 / 2 ∧
      haltTheory forwardAddress univ (hTue .B) = 1 / 4
```

```lean
/-- **Simple Bayes + regularity, without total probability, as a stream theory**: the forward
slot bridge (follow Sunday's Beauty to a room; halt if the room is empty). It reproduces Simple
Bayes at every non-anthropic history and gives every possible event positive probability. It
is not certain of waking, and that is the failure of total probability.

It is the census theory of Armstrong's inert-duplicate problem
(`haltTheory_forward_eq_inert_census`), which he describes as "redefining the problem to be a
different problem": the theory attacks "not [...] the mutual exclusivity of `h₁` and `h₂`, but
the exhaustiveness". Here the quarter of the weight that ends on Sunday is on a stream no agent
of Duplicate Sleeping Beauty has. -/
theorem forward_pair :
    SimpleBayes setup (haltTheory forwardAddress) ∧ Regular setup (haltTheory forwardAddress) ∧
      ¬ TotalProbability setup (haltTheory forwardAddress)
```

```lean
/-- **The forward slot bridge's conditionals in heads are SIA's at every history of the
experiment**: Sunday, Monday, and both Tuesday labels (`1/2`, `1/3`, `1/2`, `0`). -/
theorem haltTheory_forward_div_eq_sia :
    ∀ h ∈ ([hSun, hMon, hTue .A, hTue .B] : List (List Obs)),
      haltTheory forwardAddress {.H} h / haltTheory forwardAddress univ h =
        setup.sia {.H} h
```

```lean
/-- The backward slot bridge with no weight off the threads: one for each complete life. -/
def backwardAddress : Bridge Coin Stage :=
  ⟨fun _ s => match s with
    | .tue _ => 1
    | _ => 0⟩
```

```lean
theorem leafOnly_backwardAddress : backwardAddress.LeafOnly dup dup.memory
```

```lean
/-- Every theory of a bridge of Duplicate Sleeping Beauty, stopping or not, fails one of the
three desiderata. -/
theorem not_desiderata_haltTheory (b : Bridge Coin Stage) : ¬ Desiderata setup (haltTheory b)
```

```lean
/-- The prior weight of the stream of a stage under a bridge that may stop there. -/
noncomputable def stageWeight (b : Bridge W' S') (i : W' × S') : ℝ≥0∞ :=
  if i.2 ∈ X.stages i.1 then ENNReal.ofReal (X.prior i.1 * b.sel i.1 i.2 : ℚ) else 0
```

```lean
/-- **The stream weight of a bridge that may stop is a stream mixture** of the streams of the
stages, in the sense of `SOA/Stream/Mixture.lean`. -/
theorem ofReal_rhoAll_eq_mixture [Fintype W'] [Fintype S'] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W' S'} (hb : b.Nonneg) (h : List α') :
    ENNReal.ofReal (rhoAll X L b univ h : ℚ) =
      SOA.Stream.mixture (stageWeight X b) (threadHypothesis X L) h
```

```lean
/-- The SIA stream theory: every complete life weighs its world's prior. -/
noncomputable def siaStream (S : Setup W O α) : Theory W α :=
  S.streamTheory fun w _ => S.prior w
```

```lean
theorem through_prior_of_noDuplication (hS : S.NoDuplication) (w : W) (h : List α) :
    S.through (fun w _ => S.prior w) w h = S.prior w * S.count w h
```

```lean
/-- **Post I, the consistency half.** Without duplication, the theory that weighs each life by
its world's prior satisfies all three desiderata: Simple Bayes, regularity, total probability.
Creation, death, and non-existence of agents are all allowed. -/
theorem desiderata_siaStream [DecidableEq W] (hS : S.NoDuplication)
    (hne : ∃ w, (S.present w).Nonempty) :
    Desiderata S S.siaStream
```

```lean
/-- **Post I, the identification half.** Without duplication the conditionals of this theory
are SIA's at every possible history, anthropic or not. -/
theorem siaStream_cond (hS : S.NoDuplication) {h : List α} (hp : S.Possible h) (E : Finset W) :
    S.siaStream E h / S.siaStream univ h = S.sia E h
```

```lean
/-- **Creation instead of duplication.** As Duplicate Sleeping Beauty, except that on tails the
room-`B` occupant is a *new* agent, not a copy: she has no Sunday. -/
noncomputable def birth : Setup Coin Side Duplication.Obs :=
  Setup.ofLives (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    DSB.occupants (fun _ r => if r = .A then Duplication.hTue .A else [.wake, .room .B])
```

```lean
/-- **Armstrong: "Giving birth or creating new agents is not a problem."** The same coin, rooms
and labels as Duplicate Sleeping Beauty, with the copy replaced by a new agent, and all three
desiderata hold. -/
theorem desiderata_birth : ∃ Q, Desiderata birth Q
```

```lean
/-- **Uniform duplication is harmless.** If every world splits into the same number `k ≥ 1` of
agents, who share their history up to the split, the census theory (each agent of `w` weighs
`p(w)/k`) satisfies all three desiderata. So Armstrong's impossibility uses a duplication whose
branching *differs between worlds*. This sharpens post II's "no reasonable probability theory
can stay consistent across a duplication event"; it does not contradict it, since that claim
is about some duplication event, not every one. -/
theorem desiderata_census_ofSplit [DecidableEq W] (prior : W → ℝ) (prior_pos : ∀ w, 0 < prior w)
    (sum_prior : ∑ w, prior w = 1) (present : W → Finset O) (life : W → O → List α) (d k : ℕ)
    (hk : ∀ w, (present w).card = k) (hk0 : k ≠ 0)
    (hsplit : ∀ w, ∀ o ∈ present w, ∀ o' ∈ present w, (life w o).take d = (life w o').take d) :
    Desiderata (ofSplit prior prior_pos sum_prior present life d)
      ((ofSplit prior prior_pos sum_prior present life d).streamTheory fun w _ => prior w / k)
```

```lean
/-- Observations for the variants below: Sunday, waking, a room label from any type of rooms,
and a reveal of the coin. -/
inductive VObs (R : Type) where
  /-- Sunday, before the duplication. -/
  | sunday
  /-- Waking on Monday. -/
  | awake
  /-- Being told the room on Tuesday. -/
  | room (r : R)
  /-- Being shown the coin. -/
  | reveal (c : Coin)
  deriving DecidableEq
```

```lean
/-- **Symmetric duplication.** Fair coin; in *both* worlds Beauty is duplicated after Sunday
into rooms `A` and `B`; on Tuesday each copy learns her room and the coin. -/
noncomputable def symmetric : Setup Coin Side (VObs Side) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun _ => univ) (fun c r => [.sunday, .awake, .room r, .reveal c]) 1
```

```lean
/-- It is a genuine duplication: one agent on Sunday, two indistinguishable copies on Monday. -/
theorem symmetric_duplicates (c : Coin) :
    symmetric.count c [.sunday] = 1 ∧ symmetric.count c [.sunday, .awake] = 2
```

```lean
/-- **Consistency across a duplication event with equal branching.** In symmetric duplication
the census theory satisfies Simple Bayes, regularity and total probability. -/
theorem desiderata_symmetric : ∃ Q, Desiderata symmetric Q
```

```lean
/-- **Inert duplication** (Armstrong's footnote: "duplicates that are created in the heads
world and immediately deleted"): as Duplicate Sleeping Beauty, but on heads a duplicate is also
made and immediately destroyed; it never sees more than Sunday. Observers: `some r` for the
copy in room `r`, `none` for the inert duplicate. -/
noncomputable def inert : Setup Coin (Option Side) Obs :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun c => match c with | .H => {some .A, none} | .T => {some .A, some .B})
    (fun _ o => match o with | some r => hTue r | none => hSun) 1
```

```lean
/-- Inert duplication escapes the impossibility: the census theory satisfies all three
desiderata (both worlds now branch into two). -/
theorem desiderata_inert :
    Desiderata inert (inert.streamTheory fun c _ => inert.prior c / 2)
```

```lean
theorem inert_count_hTue_A (c : Coin) : inert.count c (hTue .A) = 1
```

```lean
theorem inert_count_hTue_B_H : inert.count .H (hTue .B) = 0
```

```lean
theorem inert_count_hTue_B_T : inert.count .T (hTue .B) = 1
```

```lean
theorem inert_count_hSun (c : Coin) : inert.count c hSun = 1
```

```lean
/-- **What the desiderata force under inert duplication**: `Q(h₁)/2 + Q(h₂) = 1/2`. -/
theorem inert_constraint {Q : Theory Coin Obs} (hQ : Desiderata inert Q) :
    Q univ (hTue .A) / 2 + Q univ (hTue .B) = 1 / 2
```

```lean
/-- **Armstrong's footnote numbers are not consistent.** He writes: "the only reasonable
probability assignments are `Q(h₁) = 3/4`, `Q(h₂) = 1/4`, and the probability of being a dead
duplicate is `1/4`". These sum to `5/4`, and no theory satisfying the desiderata has the first
two. -/
theorem inert_not_three_quarters {Q : Theory Coin Obs} (hQ : Desiderata inert Q) :
    ¬ (Q univ (hTue .A) = 3 / 4 ∧ Q univ (hTue .B) = 1 / 4)
```

```lean
/-- The census theory under inert duplication gives `Q(h₁) = 1/2`, `Q(h₂) = 1/4`, leaving `1/4`
for the dead duplicate: Armstrong's `1/4` for the duplicate and for `h₂`, but `1/2` for `h₁`. -/
theorem inert_census_values :
    inert.streamTheory (fun c _ => inert.prior c / 2) univ (hTue .A) = 1 / 2 ∧
      inert.streamTheory (fun c _ => inert.prior c / 2) univ (hTue .B) = 1 / 4
```

```lean
/-- The weights of the forward slot bridge of Duplicate Sleeping Beauty are twice the weights of
the census of the inert-duplicate problem, at every world and history. -/
theorem forward_weight_eq_inert (c : Coin) (h : List Obs) :
    ((rhoAll dup dup.memory forwardAddress {c} h : ℚ) : ℝ) =
      2 * inert.through (fun c _ => inert.prior c / 2) c h
```

```lean
/-- **The forward slot bridge's theory of Duplicate Sleeping Beauty is the census theory of the
inert-duplicate problem**, the theory that satisfies all three desiderata there
(`desiderata_inert`). Armstrong on inert duplicates: "This 'works' (in as much as redefining the
problem to be a different problem can be considered to work) because they are not attacking the
mutual exclusivity of `h₁` and `h₂`, but the exhaustiveness. [...] That means that
`Q(h₁) + Q(h₂) < 1`, with some of the probability going to the dead duplicate." In Duplicate
Sleeping Beauty there is no dead duplicate: the forward slot bridge puts that weight on a
stream that ends on Sunday in the heads world, which no agent has. -/
theorem haltTheory_forward_eq_inert_census :
    haltTheory forwardAddress = inert.streamTheory (fun c _ => inert.prior c / 2)
```

```lean
/-- **Chosen world-size Sleeping Beauty** (post II: "on Sunday, Sleeping Beauty gets to choose
how many total duplicates of her would exist in the tails world, from one to a billion"): on
tails there are `n + 1` copies, in rooms `0, …, n`; on heads one, in room `0`. -/
noncomputable def chosen (n : ℕ) : Setup Coin (Fin (n + 1)) (VObs (Fin (n + 1))) :=
  Setup.ofSplit (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Coin.sum_eq]; norm_num)
    (fun c => match c with | .H => {0} | .T => univ) (fun _ r => [.sunday, .awake, .room r]) 1
```

```lean
theorem chosen_count_monday_H (n : ℕ) : (chosen n).count .H [.sunday, .awake] = 1
```

```lean
theorem chosen_count_monday_T (n : ℕ) : (chosen n).count .T [.sunday, .awake] = n + 1
```

```lean
theorem chosen_count_sunday (n : ℕ) (c : Coin) : (chosen n).count c [.sunday] = 1
```

```lean
/-- SIA on Monday: `P(heads) = 1/(n + 2)` with `n + 1` tails copies. -/
theorem chosen_sia_monday (n : ℕ) : (chosen n).sia {.H} [.sunday, .awake] = 1 / (n + 2)
```

```lean
/-- SIA on Sunday: `1/2`, whatever is chosen. -/
theorem chosen_sia_sunday (n : ℕ) : (chosen n).sia {.H} [.sunday] = 1 / 2
```

```lean
/-- **The power to change the past** (post II): by choosing `n` on Sunday, Beauty sets her
Monday SIA credence in the already-tossed coin's heads to `1/(n+2)`, strictly decreasing in
`n`; with one tails copy it stays `1/2`. -/
theorem chosen_sia_strictAnti :
    StrictAnti fun n => (chosen n).sia {.H} [.sunday, .awake]
```

```lean
theorem chosen_sia_monday_zero : (chosen 0).sia {.H} [.sunday, .awake] = 1 / 2
```

```lean
/-- **A slip in post II.** "If she chooses a billion, the Monday probability of heads is
`1,000,000,000/1,000,000,001`, almost `1`." With `10⁹` tails copies, heads gets `1/(10⁹ + 1)`
and it is tails that gets `10⁹/(10⁹ + 1)`. -/
theorem chosen_sia_billion :
    (chosen (10 ^ 9 - 1)).sia {.H} [.sunday, .awake] = 1 / (10 ^ 9 + 1) ∧
      (chosen (10 ^ 9 - 1)).sia {.T} [.sunday, .awake] = 10 ^ 9 / (10 ^ 9 + 1)
```


## `SOA/Papers/Bostrom/Canon.lean`

```lean
theorem
here depends on the timing of the event: the past/future distinction is in this prose only.
```

```lean
class the history gives you (the humans with that rank) is the address
  bridge on her, and has no shift (`doomsday_historyClass`).
* For a mixture `x • address + y • census` the factor is `(x + y / N w₁) / (x + y / N w₂)`
  (`doomsday_mix`), and it exceeds `1` **iff `y > 0`** (`one_lt_mixFactor_iff`).
```

```lean
/-- The stages of a human of birth rank `r`: now, and later. -/
inductive Stage
  /-- The human of birth rank `r` at the time of the question. -/
  | now (r : ℕ)
  /-- The same human later, when the outcome is seen. -/
  | later (r : ℕ)
  deriving DecidableEq
```

```lean
/-- The birth rank of the human a stage belongs to. -/
def Stage.birthRank : Stage → ℕ
  | .now r => r
  | .later r => r
```

```lean
/-- Observations: what a human knows now (`label`), and the outcome she sees later. -/
inductive Obs (α β : Type*)
  /-- What the human knows about herself now. -/
  | label (a : α)
  /-- The outcome observed later. -/
  | outcome (x : β)
  deriving DecidableEq
```

```lean
/-- Each human's later stage continues her present one; humans do not continue each other. -/
def lineage : Lineage Stage where
  parent
    | .now _ => none
    | .later r => some (.now r)
  rank
    | .now _ => 0
    | .later _ => 1
  rank_lt := by
    rintro (r | r) p h
    · simp only [reduceCtorEq] at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
```

```lean
/-- The lineage of a population experiment, the same in every world. -/
def lin (W : Type*) : W → Lineage Stage := fun _ => lineage
```

```lean
/-- **The population experiment.** World `w` has `N w` humans. The human of rank `r` observes
`label r` now and `reveal w` later. -/
def pop (prior : W → ℚ) (N : W → ℕ) (label : ℕ → α) (reveal : W → β) :
    Experiment W Stage (Obs α β) where
  prior := prior
  stages w := (range (N w)).image .now ∪ (range (N w)).image .later
  body := lin W
  memory := lin W
  obs w s :=
    match s with
    | .now r => .label (label r)
    | .later _ => .outcome (reveal w)
```

```lean
theorem later_injective : Function.Injective Stage.later := fun _ _ h => Stage.later.inj h
```

```lean
/-- The threads of a world are its humans. -/
theorem threads_pop (w : W) :
    threads (pop prior N label reveal) (lin W) w = (range (N w)).image .later
```

```lean
/-- A human's stream: what she knows now, then the outcome. -/
theorem stream_later (w : W) (r : ℕ) :
    stream (pop prior N label reveal) (lin W) w (.later r) =
      [.label (label r), .outcome (reveal w)] := rfl
```

```lean
theorem card_threads_pop (w : W) :
    (threads (pop prior N label reveal) (lin W) w).card = N w
```

```lean
/-- The census bridge gives each human of world `w` weight `1 / N w`. -/
theorem census_sel (w : W) (s : Stage) :
    (census (pop prior N label reveal) (lin W)).sel w s = 1 / N w
```

```lean
/-- The stream weight of "I observe `a` now": the weight of the humans whose label is `a`. -/
theorem rho_label (b : Bridge W Stage) (E : Finset W) (a : α) :
    rho (pop prior N label reveal) (lin W) b E [.label a] =
      ∑ w ∈ E, prior w * ∑ r ∈ range (N w), if label r = a then b.sel w (.later r) else 0
```

```lean
/-- The stream weight of "I observe `a` now and `x` later" is that of "I observe `a` now" in
the worlds whose outcome is `x`. -/
theorem rho_label_outcome (b : Bridge W Stage) (E : Finset W) (a : α) (x : β) :
    rho (pop prior N label reveal) (lin W) b E [.label a, .outcome x] =
      rho (pop prior N label reveal) (lin W) b (E.filter fun w => reveal w = x) [.label a]
```

```lean
/-- **A prediction is a credence about the world.** The stream's conditional probability of
seeing the outcome `x` later, given what she observes now, is her credence that the world is
one with outcome `x`. True by construction: the later observation `reveal w` is a function of
the world. -/
theorem predict_eq_cred [Fintype W] (b : Bridge W Stage) (a : α) (x : β) :
    rho (pop prior N label reveal) (lin W) b univ [.label a, .outcome x] /
        rho (pop prior N label reveal) (lin W) b univ [.label a] =
      cred (pop prior N label reveal) (lin W) b (univ.filter fun w => reveal w = x)
        [.label a]
```

```lean
/-- The odds of world `w₁` against world `w₂` at the history `h`: the ratio of the stream
weights. -/
def odds [DecidableEq W] (b : Bridge W S) (h : List α) (w₁ w₂ : W) : ℚ :=
  rho X L b {w₁} h / rho X L b {w₂} h
```

```lean
/-- The odds are the ratio of the credences, when the history has nonzero weight. -/
theorem cred_div_cred [DecidableEq W] [Fintype W] (b : Bridge W S) {h : List α}
    (hZ : rho X L b univ h ≠ 0) (w₁ w₂ : W) :
    cred X L b {w₁} h / cred X L b {w₂} h = odds X L b h w₁ w₂
```

```lean
/-- A fixed address code: the human of birth rank `r` has weight `c r` in every world. With
`c r = 2 ^ (-|code r|)` for a prefix code this is a family of programs "output the stream of
human number `r`", and `∑ r, c r ≤ 1` (Kraft). -/
def codeBridge (c : ℕ → ℚ) : Bridge W Stage := ⟨fun _ s => c s.birthRank⟩
```

```lean
/-- The history of a human who knows that her birth rank is `r`. -/
abbrev rankHistory (r : ℕ) : List (Obs ℕ β) := [.label r]
```

```lean
/-- The weight of "my birth rank is `r`" in world `w`: the prior times the bridge's weight on
the human of rank `r`, if she exists. -/
theorem rho_rank (b : Bridge W Stage) (w : W) (r : ℕ) :
    rho (pop prior N id reveal) (lin W) b {w} (rankHistory r) =
      prior w * if r < N w then b.sel w (.later r) else 0
```

```lean
/-- **Doomsday shift (SSA).** A census over all humans, for the human of birth rank `r`,
multiplies the prior odds of world `w₁` against world `w₂` by `N w₂ / N w₁`: Leslie's
calculation, *Anthropic Bias* ch. 6, eq. (#). -/
theorem doomsday_census {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W) (census (pop prior N id reveal) (lin W))
        (rankHistory r) w₁ w₂ = prior w₁ / prior w₂ * (N w₂ / N w₁)
```

```lean
/-- **No Doomsday shift for a bridge that weighs her the same in both worlds.** -/
theorem doomsday_of_sel_eq {b : Bridge W Stage} {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁)
    (h₂ : r < N w₂) (hb : b.sel w₁ (.later r) = b.sel w₂ (.later r))
    (h0 : b.sel w₂ (.later r) ≠ 0) :
    odds (pop prior N id reveal) (lin W) b (rankHistory r) w₁ w₂ = prior w₁ / prior w₂
```

```lean
/-- **No Doomsday shift (SIA).** The address bridge leaves the odds between any two worlds in
which rank `r` exists at their prior value. Bostrom, ch. 7: "That SIA and DA exactly cancel
each other was first showed by Kopf et al. in 1994". -/
theorem doomsday_address {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W) address (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂
```

```lean
/-- No Doomsday shift for any fixed address code that can name her. -/
theorem doomsday_code (c : ℕ → ℚ) {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂)
    (hc : c r ≠ 0) :
    odds (pop prior N id reveal) (lin W) (codeBridge c) (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂
```

```lean
/-- **No Doomsday shift (SIA), on events.** If every world has more than `r` humans, the
address bridge's credence for the human of rank `r` is the prior, on every event. -/
theorem doomsday_address_cred [Fintype W] {r : ℕ} (hr : ∀ w, r < N w) (E : Finset W) :
    cred (pop prior N id reveal) (lin W) address E (rankHistory r) =
      (∑ w ∈ E, prior w) / ∑ w, prior w
```

```lean
/-- The census over the class her history gives her: the humans with her birth rank. In a
world where she exists it gives her weight one. -/
theorem descriptionCensus_birthRank_sel {r : ℕ} {w : W} (h : r < N w) :
    (descriptionCensus (pop prior N id reveal) (lin W) (fun _ s => s.birthRank) r).sel w
      (.later r) = 1
```

```lean
/-- **No Doomsday shift with the reference class the history gives you** (Armstrong, SOA post
§2.6: "the reference class is not something you get to choose: the history `h` will give it to
you"). The census over the humans who share her birth rank is the address bridge on her.
Definitional in this model: humans differ by birth rank only, so that class is a singleton. -/
theorem doomsday_historyClass {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W)
        (descriptionCensus (pop prior N id reveal) (lin W) (fun _ s => s.birthRank) r)
        (rankHistory r) w₁ w₂ = prior w₁ / prior w₂
```

```lean
/-- **The mixture interpolates.** Under `x • address + y • census` the prior odds are
multiplied by `(x + y / N w₁) / (x + y / N w₂)`: the census factor `N w₂ / N w₁` at `x = 0`, no
shift at `y = 0`. -/
theorem doomsday_mix (x y : ℚ) {r : ℕ} {w₁ w₂ : W} (h₁ : r < N w₁) (h₂ : r < N w₂) :
    odds (pop prior N id reveal) (lin W)
        (Bridge.mix x y address (census (pop prior N id reveal) (lin W))) (rankHistory r) w₁ w₂ =
      prior w₁ / prior w₂ * ((x + y / N w₁) / (x + y / N w₂))
```

```lean
/-- **The Doomsday shift is there iff the census carries weight.** For program weights
`x, y ≥ 0`, not both zero, and a smaller world `w₁`, the mixture's factor exceeds `1` exactly
when `y > 0`. "No Doomsday" is the case `y = 0`. -/
theorem one_lt_mixFactor_iff {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) {n₁ n₂ : ℕ}
    (h₁ : 0 < n₁) (h₁₂ : n₁ < n₂) :
    1 < (x + y / n₁) / (x + y / n₂) ↔ 0 < y
```

```lean
/-- Given the world and her rank, the census's weight is `1 / N w` of the address's. This
unfolds the two definitions (`1 / N w` against `1`). It is a relative statement: the ratio
falls with the population. It is not a likelihood ratio between semimeasures, since `address`
is not normalised; see `rho_census_eq_rho_flatCode_mul` for a Kraft code, against which the
census is the heavier bridge. -/
theorem rho_census_eq_rho_address_div (w : W) (r : ℕ) :
    rho (pop prior N id reveal) (lin W) (census (pop prior N id reveal) (lin W)) {w}
        (rankHistory r) =
      rho (pop prior N id reveal) (lin W) address {w} (rankHistory r) / N w
```

```lean
/-- Bostrom's prior: `P(H₁) = 5%` (`true`), `P(H₂) = 95%` (`false`). -/
def bostromPrior (w : Bool) : ℚ := if w then 1 / 20 else 19 / 20
```

```lean
/-- Total humans: `2·10¹¹` under `H₁`, `2·10¹⁴` under `H₂`. -/
def bostromN (w : Bool) : ℕ := if w then 200 * 10 ^ 9 else 200 * 10 ^ 12
```

```lean
/-- The census turns prior odds `1 : 19` into `1000 : 19`. -/
theorem doomsday_bostrom :
    odds (pop bostromPrior bostromN id id) (lin Bool)
      (census (pop bostromPrior bostromN id id) (lin Bool)) (rankHistory (60 * 10 ^ 9))
      true false = 1000 / 19
```

```lean
/-- Bostrom's posterior: `P(H₁ | R) = 1000/1019 ≈ 0.98`. -/
theorem doomsday_bostrom_cred :
    cred (pop bostromPrior bostromN id id) (lin Bool)
      (census (pop bostromPrior bostromN id id) (lin Bool)) {true}
      (rankHistory (60 * 10 ^ 9)) = 1000 / 1019
```

```lean
/-- The census and address verdicts differ on Bostrom's numbers: `1000/19` against `1/19`. -/
theorem doomsday_bostrom_census_ne_address :
    odds (pop bostromPrior bostromN id id) (lin Bool)
        (census (pop bostromPrior bostromN id id) (lin Bool)) (rankHistory (60 * 10 ^ 9))
        true false ≠
      odds (pop bostromPrior bostromN id id) (lin Bool) address (rankHistory (60 * 10 ^ 9))
        true false
```

```lean
/-- The history of an observer who knows nothing that distinguishes her from the others. -/
abbrev blankHistory : List (Obs Unit β) := [.label ()]
```

```lean
/-- The weight of "I am an observer" in world `w`: the bridge's total weight on its humans. -/
theorem rho_blank (b : Bridge W Stage) (w : W) :
    rho (pop prior N (fun _ => ()) reveal) (lin W) b {w} blankHistory =
      prior w * ∑ r ∈ range (N w), b.sel w (.later r)
```

```lean
/-- **The Presumptuous Philosopher (SIA).** With weight one per observer the prior odds of `w₁`
against `w₂` are multiplied by `N w₁ / N w₂`. -/
theorem presumptuous_address (w₁ w₂ : W) :
    odds (pop prior N (fun _ => ()) reveal) (lin W) address blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * (N w₁ / N w₂)
```

```lean
/-- **SSA is indifferent to population size.** The census returns the prior odds between two
worlds that have observers. -/
theorem presumptuous_census {w₁ w₂ : W} (h₁ : 0 < N w₁) (h₂ : 0 < N w₂) :
    odds (pop prior N (fun _ => ()) reveal) (lin W)
        (census (pop prior N (fun _ => ()) reveal) (lin W)) blankHistory w₁ w₂ =
      prior w₁ / prior w₂
```

```lean
/-- **The mixture is presumptuous unless the address bridge carries negligible weight.** Under
`x • address + y • census` the prior odds are multiplied by `(x N w₁ + y) / (x N w₂ + y)`: the
factor is `1` at `x = 0` and `N w₁ / N w₂` at `y = 0`. -/
theorem presumptuous_mix (x y : ℚ) {w₁ w₂ : W} (h₁ : 0 < N w₁) (h₂ : 0 < N w₂) :
    odds (pop prior N (fun _ => ()) reveal) (lin W)
        (Bridge.mix x y address (census (pop prior N (fun _ => ()) reveal) (lin W)))
        blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * ((x * N w₁ + y) / (x * N w₂ + y))
```

```lean
/-- **A fixed address code.** If the human of rank `r` costs `c r` in every world, the factor
is the ratio of the code masses of the two populations. -/
theorem presumptuous_code (c : ℕ → ℚ) (w₁ w₂ : W) :
    odds (pop prior N (fun _ => ()) reveal) (lin W) (codeBridge c) blankHistory w₁ w₂ =
      prior w₁ / prior w₂ * ((∑ r ∈ range (N w₁), c r) / ∑ r ∈ range (N w₂), c r)
```

```lean
/-- **A code-dependent floor for the philosopher's factor.** If the address code satisfies
Kraft's inequality on the larger world (`∑_{r < N w₂} c r ≤ 1`), the odds of the small world
`w₁` are at least the prior odds times its own code mass `∑_{r < N w₁} c r`, however large `w₂`
is. The floor is only as good as the code: for the fixed-length code `flatCode` it is below
`N w₁ / N w₂` on Bostrom's numbers (`flatCode_floor_lt`), and that code gives the philosopher's
full factor (`presumptuous_flatCode`). So this bound does not exclude the trillion. -/
theorem le_odds_code (c : ℕ → ℚ) (hc : ∀ r, 0 ≤ c r) {w₁ w₂ : W} (hp₁ : 0 ≤ prior w₁)
    (hp₂ : 0 < prior w₂) (hpos : 0 < ∑ r ∈ range (N w₂), c r)
    (hkraft : ∑ r ∈ range (N w₂), c r ≤ 1) :
    prior w₁ / prior w₂ * ∑ r ∈ range (N w₁), c r ≤
      odds (pop prior N (fun _ => ()) reveal) (lin W) (codeBridge c) blankHistory w₁ w₂
```

```lean
/-- Bostrom's numbers: with weight one per observer and equal priors, the odds of `T₁`
(`10²⁴` observers) against `T₂` (`10³⁶`) are `10⁻¹²`. -/
theorem presumptuous_bostrom :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
      (fun _ => ()) id) (lin Bool) address blankHistory true false = 1 / 10 ^ 12
```

```lean
/-- Under the census the same odds are the prior odds, `1`. -/
theorem presumptuous_bostrom_census :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
        (fun _ => ()) id) (lin Bool)
      (census (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
        (fun _ => ()) id) (lin Bool)) blankHistory true false = 1
```

```lean
/-- A fixed-length address code: 120 bits for each of the first `2^120` ranks. Its total mass
is `1`. -/
def flatCode (r : ℕ) : ℚ := if r < 2 ^ 120 then 1 / 2 ^ 120 else 0
```

```lean
theorem sum_flatCode {n : ℕ} (hn : n ≤ 2 ^ 120) : ∑ r ∈ range n, flatCode r = n / 2 ^ 120
```

```lean
/-- `flatCode` satisfies Kraft's inequality on Bostrom's larger world (`10³⁶` observers). -/
theorem sum_flatCode_le_one : ∑ r ∈ range (10 ^ 36), flatCode r ≤ 1
```

```lean
/-- **A Kraft-bounded address code gives the philosopher's full trillion.** On Bostrom's
numbers `flatCode` multiplies the odds of `T₁` against `T₂` by `10⁻¹²`, exactly as weight one
per observer does (`presumptuous_bostrom`). -/
theorem presumptuous_flatCode :
    odds (pop (fun _ : Bool => (1 / 2 : ℚ)) (fun w => if w then 10 ^ 24 else 10 ^ 36)
      (fun _ => ()) id) (lin Bool) (codeBridge flatCode) blankHistory true false =
        1 / 10 ^ 12
```

```lean
/-- The floor of `le_odds_code` for `flatCode` on Bostrom's numbers is `10²⁴/2¹²⁰ < 10⁻¹²`: the
bound does not exclude the trillion. -/
theorem flatCode_floor_lt :
    (1 / 2 : ℚ) / (1 / 2) * ∑ r ∈ range (10 ^ 24), flatCode r < 1 / 10 ^ 12
```

```lean
/-- **Against a Kraft address code the census is the heavier bridge.** For the observer of rank
`0` in either of Bostrom's two worlds, the census's weight is `2^120 / N w ≥ 1` times that of
`flatCode`. Compare `rho_census_eq_rho_address_div`, whose `1 / N w` is relative to the
unnormalised `address`. -/
theorem rho_census_eq_rho_flatCode_mul (prior : Bool → ℚ) (w : Bool) :
    rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (census (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)) {w}
        (rankHistory 0) =
      (2 ^ 120 / ((if w then 10 ^ 24 else 10 ^ 36 : ℕ) : ℚ)) *
      rho (pop prior (fun w => if w then 10 ^ 24 else 10 ^ 36) id id) (lin Bool)
        (codeBridge flatCode) {w} (rankHistory 0)
```

```lean
/-- The prior of a plan: the event (`true`) has probability `p`. -/
def planPrior (p : ℚ) (w : Bool) : ℚ := if w then p else 1 - p
```

```lean
/-- The population under a plan with `M` descendants unless the event happens. -/
def planN (M : ℕ) (w : Bool) : ℕ := if w then 2 else 2 + M
```

```lean
/-- The experiment of a plan: birth ranks are known, and the event is observed later. -/
abbrev plan (p : ℚ) (M : ℕ) : Experiment Bool Stage (Obs ℕ Bool) :=
  pop (planPrior p) (planN M) id id
```

```lean
theorem rho_plan (p : ℚ) (M : ℕ) (b : Bridge Bool Stage) (F : Finset Bool) (r : ℕ) :
    rho (plan p M) (lin Bool) b F (rankHistory r) =
      ∑ w ∈ F, rho (plan p M) (lin Bool) b {w} (rankHistory r)
```

```lean
theorem univ_bool : (univ : Finset Bool) = {true, false}
```

```lean
/-- **A plan under SSA.** For Adam or Eve (`r < 2`), the census credence that the event
happens is `p (2 + M) / (p (2 + M) + 2 (1 - p))`. -/
theorem plan_census_cred (p : ℚ) (M : ℕ) {r : ℕ} (hr : r < 2) :
    cred (plan p M) (lin Bool) (census (plan p M) (lin Bool)) {true} (rankHistory r) =
      p * (2 + M) / (p * (2 + M) + 2 * (1 - p))
```

```lean
/-- The stream's prediction that the event will be observed is that credence: this is Adam's
expectation of the deer. An instance of `predict_eq_cred`, true by construction. -/
theorem plan_predict (p : ℚ) (M : ℕ) (b : Bridge Bool Stage) (r : ℕ) :
    rho (plan p M) (lin Bool) b univ [.label r, .outcome true] /
        rho (plan p M) (lin Bool) b univ (rankHistory r) =
      cred (plan p M) (lin Bool) b {true} (rankHistory r)
```

```lean
/-- **With no plan the census credence is the prior.** -/
theorem plan_census_zero (p : ℚ) {r : ℕ} (hr : r < 2) :
    cred (plan p 0) (lin Bool) (census (plan p 0) (lin Bool)) {true} (rankHistory r) = p
```

```lean
/-- **The plan moves the census credence.** For `0 < p < 1` and `M ≠ 0` the census credence
that the event happens is strictly above its prior `p`. -/
theorem lt_plan_census_cred {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) {M : ℕ} (hM : M ≠ 0) {r : ℕ}
    (hr : r < 2) :
    p < cred (plan p M) (lin Bool) (census (plan p M) (lin Bool)) {true} (rankHistory r)
```

```lean
/-- **A plan under SIA.** Under the address bridge the credence is the prior, whatever the
plan. -/
theorem plan_address_cred (p : ℚ) (M : ℕ) {r : ℕ} (hr : r < 2) :
    cred (plan p M) (lin Bool) address {true} (rankHistory r) = p
```

```lean
/-- **The census credence tends to one** as the number of intended descendants grows, for any
prior `p > 0`: "Adam can then put his feet up and rationally expect with near certainty that a
wounded deer [...] will soon stroll by." -/
theorem tendsto_plan_census {p : ℚ} (hp : 0 < p) {r : ℕ} (hr : r < 2) :
    Filter.Tendsto (fun M : ℕ => ((cred (plan p M) (lin Bool) (census (plan p M) (lin Bool))
      {true} (rankHistory r) : ℚ) : ℝ)) Filter.atTop (nhds 1)
```

```lean
/-- **Lazy Adam** (second experiment; a *future* event). "The prior probability of a wounded
deer limping by their cave that morning is one in ten thousand, say." With a billion intended
descendants the census credence that the deer comes exceeds `0.9999`. -/
theorem lazyAdam_census :
    9999 / 10000 < cred (plan (1 / 10000) (10 ^ 9)) (lin Bool)
      (census (plan (1 / 10000) (10 ^ 9)) (lin Bool)) {true} (rankHistory 0)
```

```lean
/-- Under the address bridge Lazy Adam's credence stays at the prior. -/
theorem lazyAdam_address :
    cred (plan (1 / 10000) (10 ^ 9)) (lin Bool) address {true} (rankHistory 0) = 1 / 10000
```

```lean
/-- **Eve's Card Trick** (third experiment; a *past* event, not yet observed). "They form the
firm intention to have a child unless the dame of spades is top. They can then be virtually
certain that when they look at the first card, they will indeed find the dame of spades." The
card is one of `52`; the computation is Lazy Adam's with another prior. -/
theorem eveCard_census :
    9999 / 10000 < cred (plan (1 / 52) (10 ^ 9)) (lin Bool)
      (census (plan (1 / 52) (10 ^ 9)) (lin Bool)) {true} (rankHistory 1)
```

```lean
/-- **The serpent's argument** (first experiment). With prior `1/2` for "no child" and more
than `2·10⁹` descendants otherwise, Eve's census credence that she will have a child is below
`10⁻⁹`: "Eve has to conclude that the risk of her getting pregnant is negligible." -/
theorem eve_census_lt {M : ℕ} (hM : 2 * 10 ^ 9 ≤ M) :
    cred (plan (1 / 2) M) (lin Bool) (census (plan (1 / 2) M) (lin Bool)) {false}
      (rankHistory 1) < 1 / 10 ^ 9
```

```lean
/-- Number of bursts in the pattern `w`. -/
def bursts {n : ℕ} (w : Fin n → Bool) : ℕ := (univ.filter fun i => w i = true).card
```

```lean
/-- Population under UN++'s resolution. -/
def unppN (n N₀ m : ℕ) (w : Fin n → Bool) : ℕ := N₀ * m ^ bursts w
```

```lean
/-- The pattern with no bursts. -/
def noBursts (n : ℕ) : Fin n → Bool := fun _ => false
```

```lean
/-- Independent bursts, each with probability `9/10`. -/
def burstPrior (n : ℕ) (w : Fin n → Bool) : ℚ := ∏ i, if w i then 9 / 10 else 1 / 10
```

```lean
/-- The experiment of UN++. -/
abbrev unpp (n N₀ m : ℕ) : Experiment (Fin n → Bool) Stage (Obs ℕ (Fin n → Bool)) :=
  pop (burstPrior n) (unppN n N₀ m) id id
```

```lean
theorem bursts_noBursts (n : ℕ) : bursts (noBursts n) = 0
```

```lean
theorem unppN_pos {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) (w : Fin n → Bool) :
    0 < unppN n N₀ m w
```

```lean
/-- **UN++ under SSA, odds form.** For any prior, the census divides the odds of a pattern
with `k` bursts against no bursts by `m ^ k`. -/
theorem unpp_census_odds {n : ℕ} (prior : (Fin n → Bool) → ℚ) {N₀ m : ℕ} (hN₀ : N₀ ≠ 0)
    (hm : m ≠ 0) (w : Fin n → Bool) :
    odds (pop prior (unppN n N₀ m) id id) (lin _)
        (census (pop prior (unppN n N₀ m) id id) (lin _)) (rankHistory 0) w (noBursts n) =
      prior w / prior (noBursts n) / (m : ℚ) ^ bursts w
```

```lean
theorem inv_unppN {n N₀ m : ℕ} (w : Fin n → Bool) :
    (1 : ℚ) / (unppN n N₀ m w : ℕ) = 1 / N₀ * ∏ i, (if w i then 1 / (m : ℚ) else 1)
```

```lean
/-- The census weight of the present human in the world `w`. -/
theorem rho_unpp_census {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) (w : Fin n → Bool) :
    rho (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {w} (rankHistory 0) =
      1 / N₀ * ∏ i, (if w i then 9 / 10 * (1 / (m : ℚ)) else 1 / 10)
```

```lean
/-- **UN++ under SSA, Bostrom's claim.** With independent `90%` bursts, the census credence
that no burst happens is `(m / (m + 9))^n`. The prior probability is `(1/10)^n`. -/
theorem unpp_census {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    cred (unpp n N₀ m) (lin _) (census (unpp n N₀ m) (lin _)) {noBursts n} (rankHistory 0) =
      ((m : ℚ) / (m + 9)) ^ n
```

```lean
/-- **UN++ under SIA.** The address bridge returns the prior `(1/10)^n` for "no bursts",
whatever UN++ resolves. -/
theorem unpp_address {n N₀ m : ℕ} (hN₀ : N₀ ≠ 0) (hm : m ≠ 0) :
    cred (unpp n N₀ m) (lin _) address {noBursts n} (rankHistory 0) = (1 / 10 : ℚ) ^ n
```

```lean
/-- For fixed `n`, the census credence of "no bursts" tends to `1` as `m → ∞`. -/
theorem tendsto_unpp_census (n : ℕ) {N₀ : ℕ} (hN₀ : N₀ ≠ 0) :
    Filter.Tendsto (fun m : ℕ => ((cred (unpp n N₀ (m + 1)) (lin _)
        (census (unpp n N₀ (m + 1)) (lin _)) {noBursts n} (rankHistory 0) : ℚ) : ℝ))
      Filter.atTop (nhds 1)
```


## `SOA/Papers/Briggs/DutchBooksGeneral.lean`

```lean
lemma (a linear acceptance rule `d · u > 0` lies inside `{e · u ≥ 0}` only if `d` is
a nonnegative multiple of `e`); that converse is proved only for two worlds and one state
(`SOA.Problems.Betting.exists_book_iff`). Bets whose acceptance is evidence about the
world, and bets that differ between indistinguishable awakenings, are outside the setting, as
in Briggs.
-/
```

```lean
/-- Prior expectation of a bet. -/
def priorEV (cr : W → ℚ) (u : W → ℚ) : ℚ := ∑ w, cr w * u w
```

```lean
/-- Thirder value of a bet offered at every awakening in state `s`. -/
def thirderValue (cr : W → ℚ) (n : W → S → ℕ) (s : S) (u : W → ℚ) : ℚ :=
  ∑ w, cr w * n w s * u w
```

```lean
/-- A book: `a` Sunday bets and `b` awakening bets, the `k`-th offered in state `st k`. -/
structure Book (W S : Type*) (a b : ℕ) where
  /-- Sunday bets. -/
  sun : Fin a → W → ℚ
  /-- The state in which each awakening bet is offered. -/
  st : Fin b → S
  /-- Awakening bets. -/
  wake : Fin b → W → ℚ
```

```lean
/-- Net payoff in world `w`: each awakening bet is paid once per awakening in its state. -/
def Book.net {a b : ℕ} (n : W → S → ℕ) (B : Book W S a b) (w : W) : ℚ :=
  ∑ i, B.sun i w + ∑ k, (n w (B.st k) : ℚ) * B.wake k w
```

```lean
/-- A Dutch book against the awakening acceptance rule `accepts`. -/
def IsDutchBook {a b : ℕ} (cr : W → ℚ) (n : W → S → ℕ) (accepts : S → (W → ℚ) → Prop)
    (B : Book W S a b) : Prop :=
  (∀ i, 0 < priorEV cr (B.sun i)) ∧ (∀ k, accepts (B.st k) (B.wake k)) ∧ ∀ w, B.net n w < 0
```

```lean
/-- The prior expectation of the net payoff splits into Sunday expectations and thirder
values. -/
theorem sum_cr_mul_net {a b : ℕ} (cr : W → ℚ) (n : W → S → ℕ) (B : Book W S a b) :
    ∑ w, cr w * B.net n w =
      ∑ i, priorEV cr (B.sun i) + ∑ k, thirderValue cr n (B.st k) (B.wake k)
```

```lean
/-- **Dutch books are exactly accepted bets of negative thirder value.** A Dutch book exists iff
some accepted awakening bet has negative thirder value. The `⇒` direction is Briggs's immunity
at thirder odds (§3.4); the `⇐` direction is this file's addition. `cr` is the agent's actual
Sunday credence and `Book.net` one agent's wallet (see the module docstring). -/
theorem exists_dutchBook_iff (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w) (hpos : 0 < ∑ w, cr w)
    (n : W → S → ℕ) (accepts : S → (W → ℚ) → Prop) :
    (∃ a b, ∃ B : Book W S a b, IsDutchBook cr n accepts B) ↔
      ∃ s u, accepts s u ∧ thirderValue cr n s u < 0
```

```lean
/-- **Thirder odds are immune**: accepting only bets with nonnegative thirder value. -/
theorem not_isDutchBook_of_thirderOdds (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {accepts : S → (W → ℚ) → Prop}
    (h : ∀ s u, accepts s u → 0 ≤ thirderValue cr n s u) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n accepts B := fun hB =>
  let ⟨_, _, hacc, hlt⟩ := (exists_dutchBook_iff cr hcr hpos n accepts).1 ⟨a, b, B, hB⟩
  (h _ _ hacc).not_gt hlt
```

```lean
/-- A causal agent: accept iff the credence-weighted payoff at this awakening is positive. -/
def CdtAccepts (q : S → W → ℚ) (s : S) (u : W → ℚ) : Prop := 0 < ∑ w, q s w * u w
```

```lean
/-- An evidential agent: the payoff is collected at all `n w s` linked awakenings. -/
def EdtAccepts (q : S → W → ℚ) (n : W → S → ℕ) (s : S) (u : W → ℚ) : Prop :=
  0 < ∑ w, q s w * n w s * u w
```

```lean
/-- Thirder-Rule credence in world `w` at an awakening in state `s`. -/
def thirderRule (cr : W → ℚ) (n : W → S → ℕ) (s : S) (w : W) : ℚ :=
  cr w * n w s / ∑ w', cr w' * n w' s
```

```lean
/-- Halfer-Rule credence: the prior conditioned on the worlds containing state `s`. -/
def halferRule (cr : W → ℚ) (n : W → S → ℕ) (s : S) (w : W) : ℚ :=
  (if n w s = 0 then 0 else cr w) / ∑ w', (if n w' s = 0 then 0 else cr w')
```

```lean
/-- **Causal + Thirder Rule is immune** (Briggs §3.5). -/
theorem not_isDutchBook_cdt_thirderRule (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n (CdtAccepts (thirderRule cr n)) B
```

```lean
/-- **Evidential + Halfer Rule is immune** (Briggs §3.5). -/
theorem not_isDutchBook_edt_halferRule (cr : W → ℚ) (hcr : ∀ w, 0 ≤ cr w)
    (hpos : 0 < ∑ w, cr w) (n : W → S → ℕ) {a b : ℕ} (B : Book W S a b) :
    ¬ IsDutchBook cr n (EdtAccepts (halferRule cr n) n) B
```

```lean
/-- Two states: an unlabelled awakening, and the moment after being told "Monday". -/
inductive SBState
  | awake
  | toldMonday
```

```lean
/-- Awakenings: heads one, tails two; "told Monday" happens once in either world. Worlds:
`true` = heads. -/
def sbN : Bool → SBState → ℕ
  | true, .awake => 1
  | false, .awake => 2
  | _, .toldMonday => 1
```

```lean
/-- Lewis's causal credences: `1/2` on waking, `2/3` after "Monday". -/
def lewisQ : SBState → Bool → ℚ
  | .awake, w => bif w then 1 / 2 else 1 / 2
  | .toldMonday, w => bif w then 2 / 3 else 1 / 3
```

```lean
/-- **Lewis's `P+(HEADS) = 2/3` is Dutch-bookable** (with a fair-coin prior). -/
theorem lewis_told_monday_bookable :
    ∃ a b, ∃ B : Book Bool SBState a b,
      IsDutchBook (fun _ => (1 : ℚ) / 2) sbN (CdtAccepts lewisQ) B
```

```lean
/-- One information state; heads (`true`) has one awakening, tails two. -/
def sbN1 : Bool → Unit → ℕ := fun w _ => if w then 1 else 2
```

```lean
/-- The Sunday credence `1/3` in heads (as the slot stream theory assigns). -/
def sundayThird : Bool → ℚ := fun w => if w then 1 / 3 else 2 / 3
```

```lean
/-- **Keeping the Sunday credence `1/3` at awakenings is bookable**: an agent with Sunday
credence `1/3` in heads who keeps it (causally) at her awakenings accepts a bet of negative
thirder value. -/
theorem bookable_of_sunday_third :
    ∃ a b, ∃ B : Book Bool Unit a b,
      IsDutchBook sundayThird sbN1 (CdtAccepts fun _ => sundayThird) B
```

```lean
/-- With Sunday credence `1/3`, the immune causal awakening credence in heads is `1/5`. -/
theorem thirderRule_sunday_third : thirderRule sundayThird sbN1 () true = 1 / 5
```


## `SOA/Papers/Incubator/Machine.lean`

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
`SOA.labelPost (mix a c slot census)` of `SOA/FourWorld.lean`, with `a = m/2^j`, `c = k/2^j`. -/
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

```lean
/-- The incubator's world: the coin and the auxiliary variable, two bits. -/
def incWorld : PrefixDecoder Unit (Bool × Bool) :=
  fixedDecoder Unit 2 (f := fun _ p => (p.getD 0 false, p.getD 1 false))
    (Primrec.pair ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
      ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))).to₂
```

```lean
/-- The bridge's choice in world `(c, s)` from bridge number `x` and index bit `i`: an observer
`(room, coin)`, or `none`. -/
def incChoice (m k : ℕ) (c s : Bool) (x : ℕ) (i : Bool) : Option (Bool × Bool) :=
  if x < m then (if c = true ∧ s ≠ i then none else some (i, c))
  else if x < m + k then some (if c = true then s else i, c) else none
```

```lean
theorem primrec_bitsVal : Primrec bitsVal
```

```lean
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
      exact hc.comp (Primrec.pair Pri …
```

```lean
/-- The incubator's life machine: observer `(r, c)` outputs `life r c`. -/
def incLife (life : Bool → Bool → List Obs) : ParamMachine (Bool × Bool) Obs where
  run rc _ := life rc.1 rc.2
  mono _ _ _ _ := List.prefix_refl _
  comp := ((Primrec.dom_finite fun rc : Bool × Bool => life rc.1 rc.2).comp Primrec.fst).to_comp
```

```lean
/-- **The incubator machine is a composite** of a two-bit world, a `(j + 1)`-bit bridge and the
observers' lives. -/
theorem incubator_run_eq_composite (life : Bool → Bool → List Obs) (j m k : ℕ) :
    (incubatorWith life j m k).run = (composite incWorld (incBridge j m k) (incLife life)).run
```

```lean
/-- So the incubator's semimeasure is a `General.joint` of its world, bridge and life parts. -/
theorem M_incubator_eq_joint (life : Bool → Bool → List Obs) (j m k : ℕ) {h : List Obs}
    (hh : h ≠ []) :
    M (incubatorWith life j m k) h =
      SOA.General.joint (worldMeasure incWorld) (bridgeOf (incBridge j m k))
        (lifeKernel (incLife life)) h univ
```


## `SOA/Papers/Neal/FNC.lean`

```lean
/-- The probability that at least one of `n` observers, each matching independently with
probability `p`, matches: `1 - (1 - p)^n`. -/
noncomputable def matchProb (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := 1 - (1 - p) ^ n
```

```lean
theorem pow_add_mul_geom {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n + p * ∑ k ∈ range n, (1 - p) ^ k = 1
```

```lean
/-- `1 - (1 - p)^n = p · Σ_{k<n} (1 - p)^k`. -/
theorem matchProb_eq_mul {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    matchProb p n = p * ∑ k ∈ range n, (1 - p) ^ k
```

```lean
theorem matchProb_zero_right (p : ℝ≥0∞) : matchProb p 0 = 0
```

```lean
theorem matchProb_one_right {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 1 = p
```

```lean
theorem matchProb_one_left (n : ℕ) : matchProb 1 n = if n = 0 then 0 else 1
```

```lean
/-- Two observers: `1 - (1 - p)² = p (2 - p)`, written without subtraction of `p` from `2`. -/
theorem matchProb_two {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 2 = p * (1 + (1 - p))
```

```lean
theorem measurableSet_coord [MeasurableSpace D] (o : O) {A : Set D} (hA : MeasurableSet A) :
    MeasurableSet {d : O → D | d o ∈ A}
```

```lean
/-- **The chance that somebody among `S` has memories in `A`**, when every observer's detail is
drawn independently from `ν`: `1 - (1 - ν A)^{|S|}`. -/
theorem pi_someMatch [Fintype O] [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    (S : Finset O) {A : Set D} (hA : MeasurableSet A) :
    Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o ∈ A} = matchProb (ν A) S.card
```

```lean
/-- Neal's non-indexical event: somebody, among the observers `S w` who share my coarse history
in world `w`, has a detailed experience compatible with my memories `A`. -/
def someMatch (S : W → Finset O) (A : Set D) : Set (W × (O → D)) :=
  {p | ∃ o ∈ S p.1, p.2 o ∈ A}
```

```lean
theorem measurableSet_someMatch [MeasurableSpace W] [Countable O] [MeasurableSpace D]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) : MeasurableSet (someMatch S A)
```

```lean
/-- The joint law of the world and of everyone's detail: `μ` for the world, independent
detail `ν` for every candidate observer. -/
noncomputable def detailLaw [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) : Measure (W × (O → D)) :=
  μ.prod (Measure.pi fun _ : O => ν)
```

```lean
/-- `P(world ∈ E ∧ somebody has memories in A)`. -/
noncomputable def fncJoint [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (A : Set D) (E : Set W) : ℝ≥0∞ :=
  detailLaw (O := O) μ ν (E ×ˢ Set.univ ∩ someMatch S A)
```

```lean
/-- **Full non-indexical conditioning** (Neal 2006, §2.3): `P(world ∈ E | somebody in the
world has my memories)`, the memories being my coarse history (shared by the observers `S w`)
together with a fine detail in `A`. -/
noncomputable def fncPost [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (A : Set D) (E : Set W) : ℝ≥0∞ :=
  fncJoint μ ν S A E / fncJoint μ ν S A Set.univ
```

```lean
/-- The FNC weight of the world, closed form: `∫⁻_E 1 - (1 - ν A)^{|S w|}`. -/
theorem fncJoint_eq [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) {E : Set W} (hE : MeasurableSet E) :
    fncJoint μ ν S A E = ∫⁻ w in E, matchProb (ν A) (S w).card ∂μ
```

```lean
/-- The FNC posterior in closed form, for any per-observer match probability `p w` (which may
depend on the world, as Neal's `ε_A`, `ε_B` do) and any count `n w` of observers sharing my
coarse history: worlds are weighted by `1 - (1 - p w)^{n w}`. -/
noncomputable def fncPostOf [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (p : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProb (p w) (n w) ∂μ) / ∫⁻ w, matchProb (p w) (n w) ∂μ
```

```lean
/-- The FNC posterior of the detail model is the closed form with `p = ν A`, `n = |S w|`. -/
theorem fncPost_eq_fncPostOf [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {A : Set D}
    (hA : MeasurableSet A) {E : Set W} (hE : MeasurableSet E) :
    fncPost μ ν S A E = fncPostOf μ (fun w => (S w).card) (fun _ => ν A) E
```

```lean
/-- Neal's eq. (12) (his "SSA+SIA"): weight world `w` by `e w · n w`, the relative chance
`e w` that a given observer has my memories times the number `n w` who might. With `e = 1` it
is SIA by counting (`countPost`). -/
noncomputable def ssaSiaPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (e : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, e w * n w ∂μ) / ∫⁻ w, e w * n w ∂μ
```

```lean
/-- SIA by counting: weight each world by the number of observers who share my history. -/
noncomputable def countPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, (n w : ℝ≥0∞) ∂μ) / ∫⁻ w, (n w : ℝ≥0∞) ∂μ
```

```lean
theorem ssaSiaPost_one [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ssaSiaPost μ n (fun _ => 1) E = countPost μ n E
```

```lean
/-- **Without detail randomness (`p = 1`) FNC is existential conditioning**: a world counts
once if anybody shares my history, however many do. -/
theorem fncPostOf_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (E : Set W) :
    fncPostOf μ n (fun _ => 1) E = μ (E ∩ {w | n w ≠ 0}) / μ {w | n w ≠ 0}
```

```lean
/-- **FNC on the coarse history alone** (`A = univ`: no detail remembered) is the conditional
probability given "somebody shares my coarse history". -/
theorem fncPost_univ [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) {E : Set W}
    (hE : MeasurableSet E) :
    fncPost μ ν S Set.univ E = μ (E ∩ {w | (S w).Nonempty}) / μ {w | (S w).Nonempty}
```

```lean
/-- **If at most one observer can share my history, FNC is SIA for every `ε > 0`**: the
detail probability cancels exactly. -/
theorem fncPostOf_of_le_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn1 : ∀ w, n w ≤ 1)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) (E : Set W) :
    fncPostOf μ n (fun _ => ε) E = countPost μ n E
```

```lean
/-- The detail-normalised FNC weight: `matchProb (t·e) n = t · fncDensity t e n`. -/
noncomputable def fncDensity (t e : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  e * ∑ k ∈ range n, (1 - t * e) ^ k
```

```lean
theorem matchProb_mul_eq {t e : ℝ≥0∞} (h : t * e ≤ 1) (n : ℕ) :
    matchProb (t * e) n = t * fncDensity t e n
```

```lean
theorem fncDensity_le (t e : ℝ≥0∞) (n : ℕ) : fncDensity t e n ≤ e * n
```

```lean
theorem measurable_fncDensity [MeasurableSpace W] (t : ℝ≥0∞) {e : W → ℝ≥0∞} (he : Measurable e)
    {n : W → ℕ} (hn : Measurable n) : Measurable fun w => fncDensity t (e w) (n w)
```

```lean
theorem tendsto_fncDensity {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0))
    {e : ℝ≥0∞} (he : e ≠ ∞) (n : ℕ) :
    Tendsto (fun i => fncDensity (t i) e n) l (𝓝 (e * n))
```

```lean
/-- **FNC tends to Neal's SSA+SIA formula (12)** as the chance of a detailed match goes to
zero. The per-observer match probability in world `w` is `t · e w`: `e w ≤ 1` is the relative
rarity of my memories in world `w` (Neal's `ε_A`, `ε_B` up to a common factor), `t → 0` is
"more detail". The hypotheses: the expected number of would-be matches `∫ e·n` is finite and
nonzero (Neal: "the universe is not excessively huge"). The limit is taken along any
countably generated filter on which `t → 0` with `t ≠ 0` eventually (`ε → 0⁺`, or `ε₀^m` as
`m → ∞`, see `tendsto_fncPostOf_pow`). -/
theorem tendsto_fncPostOf [MeasurableSpace W] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) {n : W → ℕ} (hn : Measurable n) {e : W → ℝ≥0∞} (he : Measurable e)
    (he1 : ∀ w, e w ≤ 1) (hfin : ∫⁻ w, e w * n w ∂μ ≠ ∞) (hpos : ∫⁻ w, e w * n w ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun w => t i * e w) E) l (𝓝 (ssaSiaPost μ n e E))
```

```lean
/-- **FNC tends to SIA** (constant detail probability `ε → 0`), for finite nonzero expected
population. -/
theorem tendsto_fncPostOf_countPost [MeasurableSpace W] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 (countPost μ n E))
```

```lean
/-- **Conditioning on more observations converges to SIA.** If each further independent
detailed observation matches a given observer with probability `ε₀ ∈ (0, 1)`, then after `m`
of them the match probability is `ε₀^m`, and the FNC posterior tends to SIA as `m → ∞`. -/
theorem tendsto_fncPostOf_pow [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0) {ε₀ : ℝ≥0∞}
    (h0 : ε₀ ≠ 0) (h1 : ε₀ < 1) (E : Set W) :
    Tendsto (fun m : ℕ => fncPostOf μ n (fun _ => ε₀ ^ m) E) atTop (𝓝 (countPost μ n E))
```

```lean
/-- The uniform law on a finite world space. -/
noncomputable def uniform (V : Type*) [Fintype V] [MeasurableSpace V] : Measure V :=
  (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
```

```lean
theorem uniform_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (w : V) : uniform V {w} = (Fintype.card V : ℝ≥0∞)⁻¹
```

```lean
/-- On a finite world space, integrals over an event are finite sums. -/
theorem lintegral_restrict_fintype {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) (S : Set V) (g : V → ℝ≥0∞) :
    ∫⁻ w in S, g w ∂μ = ∑ w, S.indicator g w * μ {w}
```

```lean
/-- On the two-world space with the uniform prior, the posterior on `true` is
`m_true / (m_true + m_false)`. -/
theorem fncPostOf_bool (n : Bool → ℕ) (p : Bool → ℝ≥0∞) :
    fncPostOf (uniform Bool) n p {true} =
      matchProb (p true) (n true) / (matchProb (p true) (n true) + matchProb (p false) (n false))
```

```lean
theorem countPost_bool (n : Bool → ℕ) :
    countPost (uniform Bool) n {true} = (n true : ℝ≥0∞) / (n true + n false)
```

```lean
/-- Beauty's awakenings that share her coarse history (`true` = heads): Monday (`0`) only if
heads, Monday and Tuesday if tails. -/
def awake : Bool → Finset (Fin 2)
  | true => {0}
  | false => Finset.univ
```

```lean
theorem card_awake_true : (awake true).card = 1 := rfl
```

```lean
theorem card_awake_false : (awake false).card = 2 := rfl
```

```lean
theorem three_sub_eq {ε : ℝ≥0∞} (h : ε ≤ 1) : 3 - ε = 1 + (1 + (1 - ε))
```

```lean
/-- **Sleeping Beauty under FNC, exactly**: if each awakening independently has probability
`ε` of producing the detailed experience Beauty now remembers, `P(heads) = 1/(3 - ε)`. -/
theorem fncPostOf_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} = (3 - ε)⁻¹
```

```lean
/-- The same in Neal's detail model: Beauty's detail is drawn from any law `ν`, and she
conditions on "some awakening has a detail compatible with my memories `A`". -/
theorem fncPost_beauty {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform Bool) ν awake A {true} = (3 - ν A)⁻¹
```

```lean
/-- With memories of probability zero the FNC posterior is `0 / 0`, which is `0` here. -/
theorem fncPost_beauty_of_measure_eq_zero {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {A : Set D} (hA : MeasurableSet A) (h0 : ν A = 0) :
    fncPost (uniform Bool) ν awake A {true} = 0
```

```lean
/-- **`P(heads) → 1/3`** as the detail becomes fine (`ε → 0⁺`), via the general limit theorem. -/
theorem tendsto_fncPostOf_beauty :
    Tendsto (fun ε => fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε)
      {true}) (𝓝[>] 0) (𝓝 3⁻¹)
```

```lean
/-- **Identical experiences (`ε = 1`) give the halfer answer**: FNC without fine detail is
existential conditioning, and somebody is awake whatever the coin. -/
theorem fncPostOf_beauty_one :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => 1) {true} = 2⁻¹
```

```lean
/-- A false variant refuted: at any `ε > 0` FNC is **not** exactly SIA's `1/3` in Sleeping
Beauty; the agreement with SIA is only in the limit. -/
theorem fncPostOf_beauty_ne_third {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} ≠ 3⁻¹
```

```lean
/-- Worlds `(coin is heads, my mother's port is listed first in the Guide)`. -/
abbrev SailorWorld := Bool × Bool
```

```lean
/-- Observers who share my coarse history (the child of my mother, `0`; the other woman's
child `1` never does). I exist unless the coin lands heads and the other port is listed
first. -/
def sailorShared (w : SailorWorld) : Finset (Fin 2) :=
  if w.1 = true ∧ w.2 = false then ∅ else {0}
```

```lean
/-- After reading the Guide and finding my port listed first, my history is shared only in
worlds where it is listed first. -/
def sailorTold (w : SailorWorld) : Finset (Fin 2) :=
  if w.2 = true then {0} else ∅
```

```lean
/-- The event "the coin landed heads". -/
def sailorHeads : Set SailorWorld := {w | w.1 = true}
```

```lean
theorem countPost_sailor (S : SailorWorld → Finset (Fin 2)) :
    countPost (uniform SailorWorld) (fun w => (S w).card) sailorHeads =
      ((S (true, true)).card + (S (true, false)).card : ℝ≥0∞) /
        ((S (true, true)).card + (S (true, false)).card + (S (false, true)).card +
          (S (false, false)).card)
```

```lean
/-- **The Sailor's Child: `P(heads) = 1/3`** under FNC, for every detail law `ν` and all
memories `A` of positive probability. No limit is needed: only one child can share my history,
so the detail probability cancels. (Neal: "This 2-to-1 ratio of probabilities for what is
observed (that you were born) given Tails versus Heads leads to the probability of Heads being
1/3.") -/
theorem fncPost_sailor {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform SailorWorld) ν sailorShared A sailorHeads = 3⁻¹
```

```lean
/-- **After reading the Guide** (my port is listed first): `P(heads) = 1/2`. (Neal: "With this
additional information, your birth becomes certain, regardless of the result of the coin flip
[...] This situation is analogous to Beauty being told that it is Monday sometime after
wakening.") -/
theorem fncPost_sailor_told {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPost (uniform SailorWorld) ν sailorTold A sailorHeads = 2⁻¹
```

```lean
/-- A strict inequality between finite sums of extended reals, from termwise `≤` and one `<`. -/
theorem sum_lt_sum_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞} (hf : ∑ i ∈ s, f i ≠ ∞)
    (hle : ∀ i ∈ s, f i ≤ g i) {i : ι} (hi : i ∈ s) (hlt : f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i
```

```lean
/-- `1/(3 - ε)` is strictly increasing in `ε ∈ [0, 1]`. -/
theorem inv_three_sub_lt {ε ε' : ℝ≥0∞} (h : ε' < ε) (h1 : ε ≤ 1) : (3 - ε')⁻¹ < (3 - ε)⁻¹
```

```lean
/-- A bound on the gap between the credences `1/(3 - ε)` and `1/(3 - ε')`, `0 ≤ ε' ≤ ε ≤ 1`:
at most `ε / 4`. So the failure of `beauty_not_lawOfTotalProbability` is `O(ε)` and vanishes
when the memories are improbable (Neal's regime). Stated over `ℝ`. -/
theorem inv_three_sub_sub_le (ε ε' : ℝ) (h0 : 0 ≤ ε') (h : ε' ≤ ε) (h1 : ε ≤ 1) :
    1 / (3 - ε) - 1 / (3 - ε') ≤ ε / 4
```

```lean
/-- **More detailed memories lower Beauty's FNC credence in heads.** If the memories `A'` are
strictly less probable than `A` (for instance `A' ⊂ A` after one more observation), the FNC
credence at `A'` is strictly below the one at `A`. Both are FNC credences in the same model.

If `ν A' = 0` the value at `A'` is the convention `0 / 0 = 0`
(`fncPost_beauty_of_measure_eq_zero`), and the inequality then holds by that convention. For
`ν A' > 0` the gap is at most `ν A / 4` (`inv_three_sub_sub_le`). -/
theorem fncPost_beauty_lt_of_lt {A A' : Set D} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : ν A' < ν A) :
    fncPost (uniform Bool) ν awake A' {true} < fncPost (uniform Bool) ν awake A {true}
```

```lean
/-- The coarse instance: with no detail remembered Beauty's FNC value is `1/2`. This is the
state `A = univ`, which is not the credence of a Beauty who has detailed memories. -/
theorem fncPost_beauty_univ : fncPost (uniform Bool) ν awake Set.univ {true} = 2⁻¹
```

```lean
/-- After any uncertain detail the FNC credence in heads is below `1/2`. -/
theorem fncPost_beauty_lt_half {A : Set D} (hA : MeasurableSet A) (h : ν A ≠ 1) :
    fncPost (uniform Bool) ν awake A {true} < 2⁻¹
```

```lean
/-- **FNC credences are not the average of their refinements** (a failure of reflection, i.e.
of the law of total probability over Beauty's own exclusive histories). Beauty
remembers `A`. Her next observation will refine her memories to one of the `A' i`, each
strictly less probable than `A`. Then no probability distribution `q` over the refinements
averages the refined FNC credences back to the present one: every refinement lowers the
credence in heads, so she can predict the direction of her update.

Each FNC credence is a genuine conditional probability in `detailLaw`, and no law of
probability fails there: the events "some awakening has a detail in `A' i`" overlap in the
tails world, so they do not partition "some awakening has a detail in `A`". The gap is at most
`ν A / 4` (`inv_three_sub_sub_le`), negligible in Neal's regime. A refinement with
`ν (A' i) = 0` enters with the convention `0 / 0 = 0`.

Both sides are FNC credences. The instance `A = univ` (present credence `1/2`,
`fncPost_beauty_univ`) compares with a state in which no detail is remembered; see the caveat
in the module docstring. -/
theorem beauty_not_lawOfTotalProbability {ι : Type*} [Fintype ι] {A : Set D}
    (hA : MeasurableSet A) (A' : ι → Set D) (hA' : ∀ i, MeasurableSet (A' i))
    (hlt : ∀ i, ν (A' i) < ν A) (q : ι → ℝ≥0∞) (hq : ∑ i, q i = 1) :
    ∑ i, q i * fncPost (uniform Bool) ν awake (A' i) {true} ≠
      fncPost (uniform Bool) ν awake A {true}
```

```lean
/-- **FNC's weights of the complete details sum to more than one.** The events "somebody has
detail `x`" overlap (two awakenings can see different details), so
`Σ_x P(somebody has detail x) = 3/2 - (1/2)·Σ_x ν{x}²`. -/
theorem beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] :
    ∑ x, fncJoint (uniform Bool) ν awake {x} Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 = 1 + 2⁻¹
```

```lean
/-- Unless the detail is certain, those weights sum to strictly more than one. -/
theorem one_lt_beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D]
    (hν : ∀ x, ν {x} ≠ 1) : 1 < ∑ x, fncJoint (uniform Bool) ν awake {x} Set.univ
```

```lean
/-- A fair binary detail (a fly crawling up or down): no detail is certain. -/
theorem uniform_bool_singleton_ne_one (x : Bool) : uniform Bool {x} ≠ 1
```


## `SOA/Problems/Basic.lean`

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
theorem Coin.sum_eq {M : Type*} [AddCommMonoid M] (f : Coin → M) : ∑ c, f c = f .H + f .T
```

```lean
theorem Side.sum_eq {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ x, f x = f .A + f .B
```

```lean
theorem World.sum_eq {M : Type*} [AddCommMonoid M] (f : World → M) :
    ∑ w, f w = f ⟨.H, .A⟩ + f ⟨.H, .B⟩ + f ⟨.T, .A⟩ + f ⟨.T, .B⟩
```


## `SOA/Problems/BeautySailor.lean`

```lean
theorem its stream weights are still those of a Beauty bridge.
```

```lean
/-- The two stages of an experimental observer at the place `r`. -/
inductive Stage
  /-- Her first stage. -/
  | early (r : Side)
  /-- Her second stage. -/
  | late (r : Side)
  deriving DecidableEq
```

```lean
/-- Where a stage is: the room, or the city. -/
def Stage.location : Stage → Side
  | .early r => r
  | .late r => r
```

```lean
/-- What a stage can observe. -/
inductive Obs
  /-- Seeing the room label; growing up in the city. -/
  | place (r : Side)
  /-- The experiences that validate the setup. -/
  | setup
  deriving DecidableEq
```

```lean
/-- Each observer's second stage continues her first; nobody continues anybody else. -/
def lineage : Lineage Stage where
  parent
    | .early _ => none
    | .late r => some (.early r)
  rank
    | .early _ => 0
    | .late _ => 1
  rank_lt := by
    rintro (r | r) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h; simp
```

```lean
/-- Setup first, place second (§1.6). -/
def obsLate : Stage → Obs
  | .early _ => .setup
  | .late r => .place r
```

```lean
/-- Place first, setup second (§1.7, §1.8). -/
def obsEarly : Stage → Obs
  | .early r => .place r
  | .late _ => .setup
```

```lean
/-- The worlds of the incubator: the room of the single heads copy is physical; on tails there
is nothing for an auxiliary variable to be. -/
inductive BWorld
  /-- Heads, the copy made in room `r`. -/
  | heads (r : Side)
  /-- Tails, a copy in each room. -/
  | tails
  deriving DecidableEq
```

```lean
theorem BWorld.sum_eq {M : Type*} [AddCommMonoid M] (f : BWorld → M) :
    ∑ w, f w = f (.heads .A) + f (.heads .B) + f .tails
```

```lean
/-- The stages of a Beauty world. -/
def bStages : BWorld → Finset Stage
  | .heads r => {.early r, .late r}
  | .tails => univ
```

```lean
/-- The incubator Sleeping Beauty whose stages observe `o`. -/
def beauty (o : Stage → Obs) : Experiment BWorld Stage Obs where
  prior
    | .heads _ => 1 / 4
    | .tails => 1 / 2
  stages := bStages
  body _ := lineage
  memory _ := lineage
  obs _ := o
```

```lean
/-- Incubator Sleeping Beauty, room label after validation (§1.6). -/
abbrev beautyLate : Experiment BWorld Stage Obs := beauty obsLate
```

```lean
/-- Incubator Sleeping Beauty, room label before validation (§1.8). -/
abbrev beautyEarly : Experiment BWorld Stage Obs := beauty obsEarly
```

```lean
/-- Heads, as an event of Beauty's worlds. -/
def bHeads : Finset BWorld := {.heads .A, .heads .B}
```

```lean
/-- The stages of a Sailor world: `w.aux` is the port visited first. -/
def sStages (w : World) : Finset Stage :=
  match w.coin with
  | .H => {.early w.aux, .late w.aux}
  | .T => univ
```

```lean
/-- The Sailor's Child (§1.7). -/
def sailor : Experiment World Stage Obs where
  prior _ := 1 / 4
  stages := sStages
  body _ := lineage
  memory _ := lineage
  obs _ := obsEarly
```

```lean
/-- Heads, as an event of the Sailor's worlds. -/
def sHeads : Finset World := {⟨.H, .A⟩, ⟨.H, .B⟩}
```

```lean
/-- Forget the port order on tails. -/
def collapseWorld : World → BWorld
  | ⟨.H, x⟩ => .heads x
  | ⟨.T, _⟩ => .tails
```

```lean
/-- Is this the child conceived at the first port? -/
def birthOrder : World → Stage → Bool := fun w s => decide (s.location = w.aux)
```

```lean
/-- Where the observer is: a description available in every one of the problems. -/
def location {W : Type*} : W → Stage → Side := fun _ s => s.location
```

```lean
/-- The stream content of a thread up to time `n`. -/
def content {W : Type*} (X : Experiment W Stage Obs) (n : ℕ) : W → Stage → List Obs :=
  fun w t => (stream X X.memory w t).take n
```

```lean
theorem threads_beauty (o : Stage → Obs) :
    (∀ r, threads (beauty o) (beauty o).memory (.heads r) = {.late r}) ∧
      threads (beauty o) (beauty o).memory .tails = {.late .A, .late .B}
```

```lean
theorem beauty_prior_heads (o : Stage → Obs) (r : Side) :
    (beauty o).prior (.heads r) = 1 / 4 := rfl
```

```lean
theorem beauty_prior_tails (o : Stage → Obs) : (beauty o).prior .tails = 1 / 2 := rfl
```

```lean
theorem sailor_prior (w : World) : sailor.prior w = 1 / 4 := rfl
```

```lean
theorem threads_sailor (w : World) :
    threads sailor sailor.memory w = threads beautyEarly beautyEarly.memory (collapseWorld w)
```

```lean
theorem stream_beauty (o : Stage → Obs) (w : BWorld) (r : Side) :
    stream (beauty o) (beauty o).memory w (.late r) = [o (.early r), o (.late r)] := rfl
```

```lean
theorem stream_sailor (w : World) (t : Stage) :
    stream sailor sailor.memory w t = stream beautyEarly beautyEarly.memory (collapseWorld w) t
```

```lean
/-- The full history of the room-`A` Beauty, label late. -/
abbrev hLate : List Obs := [.setup, .place .A]
```

```lean
/-- The full history of the room-`A` Beauty with the label early, and of the Amsterdam child. -/
abbrev hEarly : List Obs := [.place .A, .setup]
```

```lean
/-- The Beauty bridge with the stream weights of a Sailor bridge: average over the port order
on tails. -/
def collapse (b : Bridge World Stage) : Bridge BWorld Stage :=
  ⟨fun w t => match w with
    | .heads x => b.sel ⟨.H, x⟩ t
    | .tails => (b.sel ⟨.T, .A⟩ t + b.sel ⟨.T, .B⟩ t) / 2⟩
```

```lean
/-- A Beauty bridge read as a Sailor bridge that ignores the port order on tails. -/
def lift (b : Bridge BWorld Stage) : Bridge World Stage := ⟨fun w t => b.sel (collapseWorld w) t⟩
```

```lean
theorem collapse_lift (b : Bridge BWorld Stage) : collapse (lift b) = b
```

```lean
theorem rho_sailor_singleton (b : Bridge World Stage) (v : BWorld) (h : List Obs) :
    rho sailor sailor.memory b (univ.filter fun w => collapseWorld w = v) h =
      rho beautyEarly beautyEarly.memory (collapse b) {v} h
```

```lean
/-- **Same attainable stream weights.** On every history and every event, a Sailor bridge has
the weights of its collapse in early-label Beauty. -/
theorem rho_sailor_eq_rho_collapse (b : Bridge World Stage) (E : Finset BWorld) (h : List Obs) :
    rho sailor sailor.memory b (univ.filter fun w => collapseWorld w ∈ E) h =
      rho beautyEarly beautyEarly.memory (collapse b) E h
```

```lean
theorem filter_collapseWorld_bHeads :
    (univ.filter fun w : World => collapseWorld w ∈ bHeads) = sHeads
```

```lean
/-- The coin credences of a Sailor bridge are those of its collapse. -/
theorem cred_sailor_eq_cred_collapse (b : Bridge World Stage) (h : List Obs) :
    cred sailor sailor.memory b sHeads h =
      cred beautyEarly beautyEarly.memory (collapse b) bHeads h
```

```lean
theorem cred_beautyLate (b : Bridge BWorld Stage) :
    cred beautyLate beautyLate.memory b bHeads hLate =
      b.sel (.heads .A) (.late .A) /
        (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A))
```

```lean
theorem cred_beautyEarly (b : Bridge BWorld Stage) :
    cred beautyEarly beautyEarly.memory b bHeads hEarly =
      b.sel (.heads .A) (.late .A) /
        (b.sel (.heads .A) (.late .A) + 2 * b.sel .tails (.late .A))
```

```lean
theorem cred_sailor (b : Bridge World Stage) :
    cred sailor sailor.memory b sHeads hEarly =
      b.sel ⟨.H, .A⟩ (.late .A) /
        (b.sel ⟨.H, .A⟩ (.late .A) + b.sel ⟨.T, .A⟩ (.late .A) + b.sel ⟨.T, .B⟩ (.late .A))
```

```lean
/-- **A description census in Beauty's problem** answers `1/2` if the description does not
separate the two tails copies and `1/3` if it does. (`d` describes the room-`A` copy in the
worlds where she exists.) -/
theorem sel_beauty_descriptionCensus {F : Type*} [DecidableEq F] (o : Stage → Obs)
    (φ : BWorld → Stage → F) (d : F) (hH : φ (.heads .A) (.late .A) = d)
    (hT : φ .tails (.late .A) = d) :
    (descriptionCensus (beauty o) (beauty o).memory φ d).sel (.heads .A) (.late .A) = 1 ∧
      (descriptionCensus (beauty o) (beauty o).memory φ d).sel .tails (.late .A) =
        if φ .tails (.late .B) = d then 1 / 2 else 1
```

```lean
theorem cred_beauty_descriptionCensus {F : Type*} [DecidableEq F]
    (φ : BWorld → Stage → F) (d : F) (hH : φ (.heads .A) (.late .A) = d)
    (hT : φ .tails (.late .A) = d) :
    cred beautyLate beautyLate.memory (descriptionCensus beautyLate beautyLate.memory φ d)
        bHeads hLate = (if φ .tails (.late .B) = d then 1 / 2 else 1 / 3) ∧
      cred beautyEarly beautyEarly.memory (descriptionCensus beautyEarly beautyEarly.memory φ d)
        bHeads hEarly = if φ .tails (.late .B) = d then 1 / 2 else 1 / 3
```

```lean
/-- **A description census in the Sailor's problem**, for a description that does not read the
port order: `1/2` if it does not separate the two children, `1/3` if it does. -/
theorem cred_sailor_descriptionCensus {F : Type*} [DecidableEq F]
    (φ : Coin → Stage → F) (d : F) (hH : φ .H (.late .A) = d) (hT : φ .T (.late .A) = d) :
    cred sailor sailor.memory (descriptionCensus sailor sailor.memory (fun w => φ w.coin) d)
        sHeads hEarly = if φ .T (.late .B) = d then 1 / 2 else 1 / 3
```

```lean
/-- **Rules that read the same description cannot split the problems.** If the Sailor's
description is a Beauty description that ignores the port order, the description census gives
the Sailor's child what it gives early-label Beauty, at every history. -/
theorem cred_sailor_descriptionCensus_comp {F : Type*} [DecidableEq F]
    (φ : BWorld → Stage → F) (d : F) (h : List Obs) :
    cred sailor sailor.memory
        (descriptionCensus sailor sailor.memory (fun w => φ (collapseWorld w)) d) sHeads h =
      cred beautyEarly beautyEarly.memory (descriptionCensus beautyEarly beautyEarly.memory φ d)
        bHeads h
```

```lean
/-- **Census over everyone: `1/2` in all three problems.** -/
theorem cred_census :
    cred beautyLate beautyLate.memory (census beautyLate beautyLate.memory) bHeads hLate = 1 / 2 ∧
      cred beautyEarly beautyEarly.memory (census beautyEarly beautyEarly.memory) bHeads hEarly
        = 1 / 2 ∧
      cred sailor sailor.memory (census sailor sailor.memory) sHeads hEarly = 1 / 2
```

```lean
/-- **Census over a location: `1/3` in all three problems.** -/
theorem cred_location :
    cred beautyLate beautyLate.memory (descriptionCensus beautyLate beautyLate.memory location .A)
        bHeads hLate = 1 / 3 ∧
      cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory location .A) bHeads hEarly = 1 / 3 ∧
      cred sailor sailor.memory (descriptionCensus sailor sailor.memory location .A) sHeads hEarly
        = 1 / 3
```

```lean
/-- **Census over the observers whose stream starts like mine** (one symbol): `1/2` for
late-label Beauty, whose first symbol is shared, and `1/3` for early-label Beauty and for the
Sailor's child, whose first symbol is the place. Content does not tell §1.8 from §1.7. -/
theorem cred_content :
    cred beautyLate beautyLate.memory
        (descriptionCensus beautyLate beautyLate.memory (content beautyLate 1) [.setup])
        bHeads hLate = 1 / 2 ∧
      cred beautyEarly beautyEarly.memory
        (descriptionCensus beautyEarly beautyEarly.memory (content beautyEarly 1) [.place .A])
        bHeads hEarly = 1 / 3 ∧
      cred sailor sailor.memory
        (descriptionCensus sailor sailor.memory (content sailor 1) [.place .A]) sHeads hEarly
        = 1 / 3
```

```lean
/-- **Census over the first-conceived child**: a rule that exists only where the port order is
physical. It gives the Amsterdam child `1/2`. -/
theorem cred_birthOrder :
    cred sailor sailor.memory (descriptionCensus sailor sailor.memory birthOrder true)
      sHeads hEarly = 1 / 2
```

```lean
/-- The port order is not a description of Beauty's problem: `birthOrder` separates the two
tails worlds that `collapseWorld` identifies. -/
theorem birthOrder_not_comp :
    ¬ ∃ φ : BWorld → Stage → Bool, birthOrder = fun w => φ (collapseWorld w)
```


## `SOA/Problems/Betting.lean`

```lean
/-- A bet: the payoff on each outcome of the coin. -/
abbrev Bet := Coin → ℚ
```

```lean
/-- How often the utility the agent cares about is paid on tails: the Sunday bet `sunday` times,
the awakening bet `waking` times. On heads each is paid once. -/
structure Wallet where
  /-- Units of the Sunday bet's tails payoff that reach the utility. -/
  sunday : ℚ
  /-- Units of the awakening bet's tails payoff that reach the utility. -/
  waking : ℚ
```

```lean
/-- Forgetful Beauty: one person, who pays the awakening bet at both awakenings. -/
def oneBody : Wallet := ⟨1, 2⟩
```

```lean
/-- A copy who counts only her own money: she inherits Sunday's bet and bets once. The mean
over the copies is the same wallet, their payoffs being equal. -/
def selfish : Wallet := ⟨1, 1⟩
```

```lean
/-- The sum over the copies: both inherit Sunday's bet and both bet. -/
def total : Wallet := ⟨2, 2⟩
```

```lean
/-- A wallet that is paid a positive number of times. -/
def Pos (m : Wallet) : Prop := 0 < m.sunday ∧ 0 < m.waking
```

```lean
/-- A consistency check on the constant: the `2` of `oneBody` is the number of awakenings on
forgetful Beauty's body thread. -/
theorem oneBody_waking : (Wallet.oneBody.waking : ℚ) =
    occurrences Forgetful.forgetful Forgetful.forgetful.body .T .wed Forgetful.hWake
```

```lean
/-- The `1` of `selfish` is the number of awakenings on a copy's body thread. -/
theorem selfish_waking (r : Side) : (Wallet.selfish.waking : ℚ) =
    occurrences Duplication.dup Duplication.dup.body .T (.tue r) Duplication.hMon
```

```lean
/-- The agent's utility after accepting `u₀` on Sunday and `u₁` at every awakening. -/
def utility (m : Wallet) (u₀ u₁ : Bet) : Coin → ℚ
  | .H => u₀ .H + u₁ .H
  | .T => m.sunday * u₀ .T + m.waking * u₁ .T
```

```lean
/-- A linear acceptance rule: accept `u` iff `dH * u H + dT * u T > 0`. -/
def Accepts (dH dT : ℚ) (u : Bet) : Prop := 0 < dH * u .H + dT * u .T
```

```lean
/-- A book against the acceptance rules `(a₀, b₀)` (Sunday) and `(a₁, b₁)` (awakenings): both
bets are accepted and the agent's utility is negative whatever the coin. -/
def Book (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) (u₀ u₁ : Bet) : Prop :=
  Accepts a₀ b₀ u₀ ∧ Accepts a₁ b₁ u₁ ∧ utility m u₀ u₁ .H < 0 ∧ utility m u₀ u₁ .T < 0
```

```lean
/-- Parallel rules cannot be booked. -/
theorem not_book_of_eq {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁)
    (he : a₀ * b₁ * m.sunday = a₁ * b₀ * m.waking) (u₀ u₁ : Bet) :
    ¬ Book m a₀ b₀ a₁ b₁ u₀ u₁
```

```lean
/-- The Sunday bet of the explicit book against non-parallel rules. -/
def bookSunday (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) : Bet
  | .H => (b₁ * m.sunday + (a₁ * m.waking + b₁ + m.waking) * b₀) /
      (a₀ * b₁ * m.sunday - a₁ * b₀ * m.waking)
  | .T => -((a₁ * m.waking + b₁ + m.waking) * a₀ + a₁ * m.waking) /
      (a₀ * b₁ * m.sunday - a₁ * b₀ * m.waking)
```

```lean
/-- The awakening bet of the explicit book: whatever makes the utility `-1` on both outcomes. -/
def bookWaking (m : Wallet) (a₀ b₀ a₁ b₁ : ℚ) : Bet
  | .H => -1 - bookSunday m a₀ b₀ a₁ b₁ .H
  | .T => (-1 - m.sunday * bookSunday m a₀ b₀ a₁ b₁ .T) / m.waking
```

```lean
/-- **The explicit book.** Against non-parallel rules, `bookSunday` and `bookWaking` are each
accepted with expected value `1` and leave the utility at `-1` whatever the coin. -/
theorem book_of_ne {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ}
    (hne : a₀ * b₁ * m.sunday ≠ a₁ * b₀ * m.waking) :
    Book m a₀ b₀ a₁ b₁ (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) ∧
      utility m (bookSunday m a₀ b₀ a₁ b₁) (bookWaking m a₀ b₀ a₁ b₁) = fun _ => -1
```

```lean
/-- **The bookability criterion.** Sunday rule `(a₀, b₀)`, awakening rule `(a₁, b₁)`, wallet
`m`: a book exists iff the rules, read in the wallet's currency, are not parallel. -/
theorem exists_book_iff {m : Wallet} (hm : m.Pos) {a₀ b₀ a₁ b₁ : ℚ} (ha₀ : 0 ≤ a₀)
    (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) :
    (∃ u₀ u₁, Book m a₀ b₀ a₁ b₁ u₀ u₁) ↔ a₀ * b₁ * m.sunday ≠ a₁ * b₀ * m.waking
```

```lean
/-- **No Sunday, no book.** A single accepted bet is not a sure loss, in any wallet. -/
theorem not_book_without_sunday {dH dT w : ℚ} (hH : 0 ≤ dH) (hT : 0 ≤ dT) (hw : 0 < w)
    (u : Bet) : ¬ (Accepts dH dT u ∧ u .H < 0 ∧ w * u .T < 0)
```

```lean
/-- The incubator has no stage before the fork: on tails the two observers' chains share no
stage, so there is nobody for a Sunday bet to be sold to. Compare
`Duplication.sun_mem_chain`. -/
theorem incubator_no_shared_stage (o : BeautySailor.Stage → BeautySailor.Obs)
    (s : BeautySailor.Stage) :
    ¬ (s ∈ ((BeautySailor.beauty o).body .tails).chain (.late .A) ∧
      s ∈ ((BeautySailor.beauty o).body .tails).chain (.late .B))
```

```lean
/-- How the awakening bet is valued. -/
inductive Decision
  /-- Causal: this acceptance brings one payoff. -/
  | causal
  /-- Evidential: the acceptances at the other awakenings are linked and counted. -/
  | evidential
  deriving DecidableEq
```

```lean
/-- An agent: a Sunday credence in heads, an awakening credence in heads, a decision rule. -/
structure Agent where
  /-- Credence in heads on Sunday. -/
  sunday : ℚ
  /-- Credence in heads at an awakening. -/
  waking : ℚ
  /-- How the awakening bet is valued. -/
  rule : Decision
```

```lean
/-- Both credences are probabilities. -/
def Proper (G : Agent) : Prop := 0 ≤ G.sunday ∧ G.sunday ≤ 1 ∧ 0 ≤ G.waking ∧ G.waking ≤ 1
```

```lean
/-- The awakening credence is the Sunday credence, as for a stream theory whose bridge is sure
to wake. -/
def Steady (G : Agent) : Prop := G.waking = G.sunday
```

```lean
/-- The weight the awakening rule puts on the tails payoff. -/
def wakingTails (m : Wallet) (G : Agent) : ℚ :=
  match G.rule with
  | .causal => 1 - G.waking
  | .evidential => (1 - G.waking) * m.waking
```

```lean
/-- The agent can be booked in wallet `m`: Sunday bets are valued at expected utility, the
awakening bet by the decision rule. -/
def Bookable (m : Wallet) (G : Agent) : Prop :=
  ∃ u₀ u₁, Book m G.sunday ((1 - G.sunday) * m.sunday) G.waking (G.wakingTails m) u₀ u₁
```

```lean
theorem bookable_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper) :
    G.Bookable m ↔ G.sunday * G.wakingTails m * m.sunday ≠
      G.waking * ((1 - G.sunday) * m.sunday) * m.waking
```

```lean
/-- **Evidential agents: booked iff the awakening credence is not the Sunday credence**, in
every wallet. -/
theorem bookable_evidential_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .evidential) : G.Bookable m ↔ G.waking ≠ G.sunday
```

```lean
/-- **Causal agents: booked iff the Sunday odds are not `m₁` times the awakening odds.** -/
theorem bookable_causal_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .causal) :
    G.Bookable m ↔ G.sunday * (1 - G.waking) ≠ G.waking * (1 - G.sunday) * m.waking
```

```lean
/-- **A steady agent with linked decisions cannot be booked**, whatever the wallet. -/
theorem not_bookable_evidential_of_steady {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .evidential) (hs : G.Steady) : ¬ G.Bookable m
```

```lean
/-- **A steady agent with causal decisions is booked iff its wallet is not paid exactly
once.** -/
theorem bookable_causal_of_steady_iff {m : Wallet} (hm : m.Pos) {G : Agent} (hG : G.Proper)
    (hr : G.rule = .causal) (hs : G.Steady) (h0 : 0 < G.sunday) (h1 : G.sunday < 1) :
    G.Bookable m ↔ m.waking ≠ 1
```

```lean
/-- With one wallet per copy, no steady causal agent is booked. -/
theorem not_bookable_causal_selfish_of_steady {G : Agent} (hG : G.Proper) (hr : G.rule = .causal)
    (hs : G.Steady) : ¬ G.Bookable Wallet.selfish
```

```lean
/-- The agent of a sure-to-wake bridge on forgetful Beauty's memory threads (`cred` reads the
bridge on threads only). -/
def forgetfulAgent (b : Bridge Coin Forgetful.Stage) (r : Decision) : Agent :=
  ⟨cred Forgetful.forgetful Forgetful.forgetful.memory b {.H} Forgetful.hSun,
    cred Forgetful.forgetful Forgetful.forgetful.memory b {.H} Forgetful.hWake, r⟩
```

```lean
/-- The agent of a sure-to-wake bridge on the duplication problem. -/
def duplicationAgent (b : Bridge Coin Duplication.Stage) (r : Decision) : Agent :=
  ⟨cred Duplication.dup Duplication.dup.memory b {.H} Duplication.hSun,
    cred Duplication.dup Duplication.dup.memory b {.H} Duplication.hMon, r⟩
```

```lean
theorem forgetfulAgent_steady (b : Bridge Coin Forgetful.Stage) (r : Decision) :
    (forgetfulAgent b r).Steady := Forgetful.cred_wake_eq_cred_sun b _
```

```lean
theorem duplicationAgent_steady (b : Bridge Coin Duplication.Stage) (r : Decision) :
    (duplicationAgent b r).Steady := Duplication.cred_mon_eq_cred_sun b _
```

```lean
theorem forgetfulAgent_proper {b : Bridge Coin Forgetful.Stage}
    (hb : b.PosOn Forgetful.forgetful Forgetful.forgetful.memory) (r : Decision) :
    (forgetfulAgent b r).Proper ∧ 0 < (forgetfulAgent b r).sunday ∧
      (forgetfulAgent b r).sunday < 1
```

```lean
theorem duplicationAgent_proper {b : Bridge Coin Duplication.Stage}
    (hb : b.PosOn Duplication.dup Duplication.dup.memory) (r : Decision) :
    (duplicationAgent b r).Proper ∧ 0 < (duplicationAgent b r).sunday ∧
      (duplicationAgent b r).sunday < 1
```

```lean
/-- **Forgetful Beauty, every sure-to-wake bridge with positive weights.** With linked decisions she cannot
be booked. With causal decisions she can: she is one person and pays twice on tails. -/
theorem forgetful_table {b : Bridge Coin Forgetful.Stage}
    (hb : b.PosOn Forgetful.forgetful Forgetful.forgetful.memory) :
    ¬ (forgetfulAgent b .evidential).Bookable Wallet.oneBody ∧
      (forgetfulAgent b .causal).Bookable Wallet.oneBody
```

```lean
/-- **Duplication, every sure-to-wake bridge with positive weights.** With linked decisions
no wallet can be booked. With causal decisions a copy counting her own money cannot be booked,
and the sum over the copies can. -/
theorem duplication_table {b : Bridge Coin Duplication.Stage}
    (hb : b.PosOn Duplication.dup Duplication.dup.memory) :
    (∀ m : Wallet, m.Pos → ¬ (duplicationAgent b .evidential).Bookable m) ∧
      ¬ (duplicationAgent b .causal).Bookable Wallet.selfish ∧
      (duplicationAgent b .causal).Bookable Wallet.total
```

```lean
/-- Lewis's halfer: `1/2` on Sunday and on waking. It is the agent of every calibrated bridge
(`Forgetful.cred_wake_of_calibrated`). -/
def halfer (r : Decision) : Agent := ⟨1 / 2, 1 / 2, r⟩
```

```lean
/-- Elga's thirder: `1/2` on Sunday, `1/3` on waking. No sure-to-wake bridge has these
credences; the forward slot bridge does (`forwardAgent_eq_thirder`), and so does SIA over
stages (`Forgetful.credC_body_count_of_calibrated`). -/
def thirder (r : Decision) : Agent := ⟨1 / 2, 1 / 3, r⟩
```

```lean
theorem forgetfulAgent_eq_halfer {b : Bridge Coin Forgetful.Stage} (hc : Forgetful.Calibrated b)
    (r : Decision) : forgetfulAgent b r = halfer r
```

```lean
/-- **The four canonical verdicts in one wallet** (Hitchcock 2004; Briggs 2010): the causal
thirder and the evidential halfer are safe, the causal halfer and the evidential thirder are
booked. -/
theorem canonical_oneBody :
    ¬ (thirder .causal).Bookable Wallet.oneBody ∧
      (thirder .evidential).Bookable Wallet.oneBody ∧
      (halfer .causal).Bookable Wallet.oneBody ∧
      ¬ (halfer .evidential).Bookable Wallet.oneBody
```

```lean
/-- **With one wallet per copy the causal verdicts swap**: the causal halfer is safe and the
causal thirder is booked. -/
theorem canonical_selfish :
    (thirder .causal).Bookable Wallet.selfish ∧ ¬ (halfer .causal).Bookable Wallet.selfish
```

```lean
/-- Briggs's bet (9) with `ε = 1`: Sunday, `-13` on heads, `16` on tails. -/
def hitchcockSunday : Bet := fun c => match c with | .H => -13 | .T => 16
```

```lean
/-- Briggs's bet (10) with `ε = 1`: each awakening, `11` on heads, `-9` on tails. -/
def hitchcockWake : Bet := fun c => match c with | .H => 11 | .T => -9
```

```lean
/-- Briggs's bet (11) with `ε = 1`: Sunday, `17` on heads, `-14` on tails. -/
def briggsSunday : Bet := fun c => match c with | .H => 17 | .T => -14
```

```lean
/-- Briggs's bet (12) with `ε = 1`: each awakening, `-19` on heads, `6` on tails. -/
def briggsWake : Bet := fun c => match c with | .H => -19 | .T => 6
```

```lean
/-- **Hitchcock's book** (Briggs's bets (9), (10), `ε = 1`) against the causal halfer in one
wallet: she loses `2` whatever the coin. -/
theorem hitchcock_book :
    Book Wallet.oneBody (1 / 2) (1 / 2) (1 / 2) (1 / 2) hitchcockSunday
        hitchcockWake ∧
      utility Wallet.oneBody hitchcockSunday hitchcockWake =
        fun _ => -2
```

```lean
/-- **Briggs's book** (bets (11), (12), `ε = 1`) against the evidential thirder in one wallet. -/
theorem briggs_book :
    Book Wallet.oneBody (1 / 2) (1 / 2) (1 / 3) (2 / 3 * 2) briggsSunday
        briggsWake ∧
      utility Wallet.oneBody briggsSunday briggsWake =
        fun _ => -2
```

```lean
/-- The backward slot bridge on forgetful Beauty (sure to wake, weight one per stream): `1/3`
on Sunday and on waking. -/
theorem forgetfulAgent_address (r : Decision) :
    forgetfulAgent address r = ⟨1 / 3, 1 / 3, r⟩
```

```lean
/-- **A book against the backward slot bridge at its own prices**: Sunday `-6` on heads and `7/2` on
tails, each awakening `5` on heads and `-2` on tails. She accepts both at credence `1/3` and
loses `1` on heads and `1/2` on tails. -/
theorem address_book :
    Book Wallet.oneBody (1 / 3) (2 / 3) (1 / 3) (2 / 3)
      (fun c => match c with | .H => -6 | .T => 7 / 2)
      (fun c => match c with | .H => 5 | .T => -2)
```

```lean
/-- **The backward slot bridge is not safe.** The verdict that the causal slot agent cannot be
booked is about an agent who buys the Sunday bet at `1/2`: that is the forward slot bridge
(`forwardAgent_oneBody`). -/
theorem address_causal_bookable : (forgetfulAgent address .causal).Bookable Wallet.oneBody
```

```lean
/-- The agent of the forward slot bridge on forgetful Beauty (`credAll`: the bridge may
halt). -/
def forwardAgent (r : Decision) : Agent :=
  ⟨credAll Forgetful.forgetful Forgetful.forgetful.memory Forgetful.forwardAddress {.H}
      Forgetful.hSun,
    credAll Forgetful.forgetful Forgetful.forgetful.memory Forgetful.forwardAddress {.H}
      Forgetful.hWake, r⟩
```

```lean
/-- **The forward slot bridge is Elga's thirder.** -/
theorem forwardAgent_eq_thirder (r : Decision) : forwardAgent r = thirder r
```

```lean
/-- **The forward slot bridge in one wallet**: safe with causal decisions, booked with
evidential ones. -/
theorem forwardAgent_oneBody :
    ¬ (forwardAgent .causal).Bookable Wallet.oneBody ∧
      (forwardAgent .evidential).Bookable Wallet.oneBody
```

```lean
/-- The thirder is not steady, so it is not the agent of any sure-to-wake bridge. -/
theorem thirder_not_steady (r : Decision) : ¬ (thirder r).Steady
```


## `SOA/Problems/ContentTestMixture.lean`

```lean
class that contains the lives of both
  subjects and of no bystander has a test of some complexity `c`, and then
  `cred ≥ 1/(3 - 2^{-c})` in every such scenario, whatever the history, the law of the lives and
  the number of bystanders. `exists_inv_le_cred_of_class`: a computable class containing `B`'s
  lives gives `cred ≥ 1/(3 - 2·2^{-c}/((m+1)(m+2)))` with `m` bystanders, by transforming every
  test (`gate`, `Universal.KU_map_le`). In particular nobody is exactly a thirder
  (`third_lt_cred`; the margin is `2·2^{-c}/((m+1)(m+2))` from the accept-everything test, which
  with no bystanders is the census over the subjects). `exists_cred_le_of_label`: a computable
  class containing `A`'s lives and none of `B`'s gives `cred ≤ 1/(2 + 2^{-c})`.
* **Early-label Beauty** (`earlyBeauty_cred`): the room label gives both classes at constant
  cost, so her credence is strictly between `1/3` and `1/2` for every universal machine on
  tests. The margins `2^{-c₁}`, `2^{-c₂}` are machine constants with no bound proved, so this
  refutes "exactly `1/2`", not "`1/2` up to a small error".
* **Late-label Beauty** (`lateBeauty_cred_after`, `lateBeauty_cred_before_eq_third`): after the
  label the …
```

```lean
class containing exactly
the pair of subjects bounds `s` below, at any history length; in a crowd some member has small
`s`. The comparison is between a *marked pair* and an *unmarked crowd member*. It is not a
comparison between Sleeping Beauty and the Sailor's Child:
```

```lean
theorem is a fact about content tests, not about bridges.
```

```lean
/-- A content test is a program `e`; it *accepts* the life `x` when it halts on `x` with output
`0`. Rejection and divergence are not distinguished, so the tests are exactly the recursively
enumerable sets of lives. -/
def Accepts (e : Code) (x : List α) : Prop := e.eval (encode x) = Part.some 0
```

```lean
/-- `gate c₀ cf e` runs the flag program `cf`; on flag `0` it answers as `c₀`, on flag `1` it
answers as `e` (provided `c₀` halts). -/
def gate (c₀ cf e : Code) : Code :=
  Code.comp (Code.prec c₀ (Code.comp e Code.left)) (Code.pair Code.id cf)
```

```lean
/-- Different tests give different gated tests. -/
theorem gate_injective (c₀ cf : Code) : Function.Injective (gate c₀ cf)
```

```lean
/-- Gating is a computable transformation of programs. -/
theorem computable_gate (c₀ cf : Code) : Computable (gate c₀ cf)
```

```lean
theorem eval_pair_id {cf : Code} {n v : ℕ} (h : cf.eval n = Part.some v) :
    (Code.pair Code.id cf).eval n = Part.some (Nat.pair n v)
```

```lean
theorem eval_gate_zero {c₀ cf e : Code} {n : ℕ} (h : cf.eval n = Part.some 0) :
    (gate c₀ cf e).eval n = c₀.eval n
```

```lean
theorem eval_gate_one {c₀ cf e : Code} {n v : ℕ} (h : cf.eval n = Part.some 1)
    (h0 : c₀.eval n = Part.some v) : (gate c₀ cf e).eval n = e.eval n
```

```lean
theorem eval_zero (n : ℕ) : Code.zero.eval n = Part.some 0 := rfl
```

```lean
/-- A computable Boolean function on lives, followed by any `v : Bool → ℕ`, has a code. -/
theorem exists_flagCode {b : List α → Bool} (hb : Computable b) (v : Bool → ℕ) :
    ∃ cf : Code, ∀ x, cf.eval (encode x) = Part.some (v (b x))
```

```lean
/-- **Disjunction with a decidable class costs a transformation of codes.** -/
theorem exists_orCode {b : List α → Bool} (hb : Computable b) :
    ∃ cf : Code, ∀ (e : Code) (x : List α),
      Accepts (gate Code.zero cf e) x ↔ (b x = true ∨ Accepts e x)
```

```lean
/-- **Conjunction with a decidable class costs a transformation of codes.** -/
theorem exists_andCode {b : List α → Bool} (hb : Computable b) :
    ∃ cf : Code, ∀ (e : Code) (x : List α),
      Accepts (gate (Code.const 1) cf e) x ↔ (b x = true ∧ Accepts e x)
```

```lean
/-- A weighting of tests is *invariant* when a computable transformation of tests loses at most
a constant factor. -/
def Invariant (wt : Code → ℝ≥0∞) : Prop :=
  ∀ g : Code → Code, Computable g → ∃ c : ℕ, ∀ e, 2⁻¹ ^ c * wt e ≤ wt (g e)
```

```lean
/-- The universal prior on tests: `2^{-K(e)}`. -/
noncomputable def testWeight (U : MonoMachine Code) (e : Code) : ℝ≥0∞ := twoPowNeg (KU U e)
```

```lean
theorem invariant_testWeight {U : MonoMachine Code} (hU : Universal U) :
    Invariant (testWeight U)
```

```lean
theorem invariant_twoPowNeg_KP {V : PrefixMachine Code} (hV : V.Optimal) :
    Invariant fun e => twoPowNeg (V.KP e)
```

```lean
theorem two_mul_four_inv : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹
```

```lean
theorem four_inv_add_four_inv : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹
```

```lean
theorem four_inv_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹
```

```lean
/-- `1/(n+2) + 1/((n+1)(n+2)) = 1/(n+1)`. -/
theorem inv_add_inv_mul (n : ℕ) :
    (((n + 2 : ℕ) : ℝ≥0∞))⁻¹ + ((((n + 1) * (n + 2) : ℕ) : ℝ≥0∞))⁻¹ = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹
```

```lean
theorem inv_succ_le_two_mul (n : ℕ) :
    (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ 2 * (((n + 2 : ℕ) : ℝ≥0∞))⁻¹
```

```lean
/-- Credence bounds from mass bounds: lower. -/
theorem inv_sub_le_div {H T k : ℝ≥0∞} (hH0 : H ≠ 0) (hH : H ≠ ⊤) (hk : k ≤ 2)
    (h : T + k * H ≤ 2 * H) : (3 - k)⁻¹ ≤ H / (H + T)
```

```lean
/-- Credence bounds from mass bounds: upper. -/
theorem div_le_inv_add {H T k : ℝ≥0∞} (hk : k ≠ ⊤) (h : (1 + k) * H ≤ T) :
    H / (H + T) ≤ (2 + k)⁻¹
```

```lean
/-- The credence is at most `1/(3 - ε)` exactly when the tails mass is at least `(2 - ε)` times
the heads mass. -/
theorem div_le_inv_sub_iff {H T ε : ℝ≥0∞} (hH : H ≠ ⊤) (hε : ε ≤ 2) :
    H / (H + T) ≤ (3 - ε)⁻¹ ↔ (2 - ε) * H ≤ T
```

```lean
/-- An incubator-type scenario with stochastic lives. `Ω` is the randomness of the lives, with
law `μ`; the two experimental subjects (`Side.A`, `Side.B`) live `subject ω s`; the bystanders,
indexed by `ι`, live `other ω i` and exist in every world. The coin and the auxiliary variable
(`SOA.Problems.World`) decide only which subjects exist. -/
structure Scenario (α : Type) where
  /-- The randomness of the lives. -/
  Ω : Type
  /-- There are finitely many outcomes. -/
  [fintypeΩ : Fintype Ω]
  /-- The law of the lives. -/
  μ : Ω → ℝ≥0∞
  /-- The law is a probability distribution. -/
  sum_μ : ∑ ω, μ ω = 1
  /-- The bystanders. -/
  ι : Type
  /-- There are finitely many bystanders. -/
  [fintypeι : Fintype ι]
  /-- The life of the experimental subject at each place. -/
  subject : Ω → Side → List α
  /-- The lives of the bystanders. -/
  other : Ω → ι → List α
```

```lean
/-- The observers of a scenario: the two subjects and the bystanders. -/
abbrev Person : Type := Side ⊕ S.ι
```

```lean
/-- Who exists: on heads only the subject at the place `w.aux`, on tails both; bystanders
always. -/
def Present (w : World) : S.Person → Prop
  | .inl s => w.coin = .T ∨ w.aux = s
  | .inr _ => True
```

```lean
/-- The life of an observer. -/
def life (ω : S.Ω) : S.Person → List α := Sum.elim (S.subject ω) (S.other ω)
```

```lean
/-- The observers of the world `w` whose life the test `e` accepts. -/
noncomputable def passers (e : Code) (w : World) (ω : S.Ω) : Finset S.Person :=
  univ.filter fun p => S.Present w p ∧ Accepts e (S.life ω p)
```

```lean
/-- The bridge of the test `e` simulates the world, selects uniformly among the observers whose
life `e` accepts, and outputs the selected observer's stream (it outputs nothing when nobody is
accepted). `selMass e w ω h` is the probability that the output begins with `h`. -/
noncomputable def selMass (e : Code) (w : World) (ω : S.Ω) (h : List α) : ℝ≥0∞ :=
  (#((S.passers e w ω).filter fun p => h <+: S.life ω p) : ℝ≥0∞) / #(S.passers e w ω)
```

```lean
/-- The number of bystanders accepted by `e`. -/
noncomputable def crowd (e : Code) (ω : S.Ω) : ℕ := #(univ.filter fun i => Accepts e (S.other ω i))
```

```lean
/-- Subject `A`'s life begins with `h` and is accepted by `e`. -/
def Own (e : Code) (h : List α) (ω : S.Ω) : Prop :=
  h <+: S.subject ω .A ∧ Accepts e (S.subject ω .A)
```

```lean
/-- Selection mass in the heads world where `A` exists, for evidence exclusive to `A`. -/
noncomputable def selHeads (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω then (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0
```

```lean
/-- Selection mass in a tails world, for evidence exclusive to `A`. -/
noncomputable def selTails (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω then
    if Accepts e (S.subject ω .B) then (((S.crowd e ω + 2 : ℕ) : ℝ≥0∞))⁻¹
    else (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹
  else 0
```

```lean
/-- What a test that accepts both subjects loses on tails. -/
noncomputable def pairPart (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω ∧ Accepts e (S.subject ω .B) then
    ((((S.crowd e ω + 1) * (S.crowd e ω + 2) : ℕ) : ℝ≥0∞))⁻¹
  else 0
```

```lean
/-- The selection mass of a test that rejects subject `B`. -/
noncomputable def soloPart (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω ∧ ¬Accepts e (S.subject ω .B) then (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0
```

```lean
/-- The stream weight of the history `h` in the world `w` under the bridge of the test `e`. -/
noncomputable def rho (e : Code) (w : World) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * S.selMass e w ω h
```

```lean
/-- The mixture of all test bridges, with weights `wt`. -/
noncomputable def mass (wt : Code → ℝ≥0∞) (w : World) (h : List α) : ℝ≥0∞ :=
  ∑' e, wt e * S.rho e w h
```

```lean
/-- The mixture weight of `h` on heads. -/
noncomputable def headsMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.mass wt ⟨.H, .A⟩ h + S.mass wt ⟨.H, .B⟩ h
```

```lean
/-- The mixture weight of `h` on tails. -/
noncomputable def tailsMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.mass wt ⟨.T, .A⟩ h + S.mass wt ⟨.T, .B⟩ h
```

```lean
/-- The mixture's credence in heads after the history `h`. -/
noncomputable def cred (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.headsMass wt h / (S.headsMass wt h + S.tailsMass wt h)
```

```lean
/-- The evidence `h` is exclusive to subject `A`: no life of subject `B` or of a bystander
begins with it. -/
def Exclusive (h : List α) : Prop :=
  ∀ ω, ¬h <+: S.subject ω .B ∧ ∀ i, ¬h <+: S.other ω i
```

```lean
/-- `agg wt F = Σ_e wt(e) Σ_ω μ(ω) F(e, ω)`. -/
noncomputable def agg (wt : Code → ℝ≥0∞) (F : Code → S.Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e, wt e * ∑ ω, S.μ ω * F e ω
```

```lean
/-- The mixture weight lost on tails by the tests that accept both subjects. -/
noncomputable def pairMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  2⁻¹ * S.agg wt fun e ω => S.pairPart e h ω
```

```lean
theorem card_filter_person (P : S.Person → Prop) [DecidablePred P] :
    #(univ.filter P) = (if P (.inl .A) then 1 else 0) + (if P (.inl .B) then 1 else 0) +
      #(univ.filter fun i : S.ι => P (.inr i))
```

```lean
theorem card_passers (e : Code) (w : World) (ω : S.Ω) : #(S.passers e w ω) =
    (if (w.coin = .T ∨ w.aux = .A) ∧ Accepts e (S.subject ω .A) then 1 else 0) +
      (if (w.coin = .T ∨ w.aux = .B) ∧ Accepts e (S.subject ω .B) then 1 else 0) +
        S.crowd e ω
```

```lean
theorem card_hits (hex : S.Exclusive h) (e : Code) (w : World) (ω : S.Ω) :
    #((S.passers e w ω).filter fun p => h <+: S.life ω p) =
      if (w.coin = .T ∨ w.aux = .A) ∧ S.Own e h ω then 1 else 0
```

```lean
theorem selMass_headsA (hex : S.Exclusive h) :
    S.selMass e ⟨.H, .A⟩ ω h = S.selHeads e h ω
```

```lean
theorem selMass_headsB (hex : S.Exclusive h) : S.selMass e ⟨.H, .B⟩ ω h = 0
```

```lean
theorem selMass_tails (hex : S.Exclusive h) (s : Side) :
    S.selMass e ⟨.T, s⟩ ω h = S.selTails e h ω
```

```lean
theorem selTails_add_pairPart (e : Code) (h : List α) (ω : S.Ω) :
    S.selTails e h ω + S.pairPart e h ω = S.selHeads e h ω
```

```lean
theorem selHeads_add_soloPart_le (e : Code) (h : List α) (ω : S.Ω) :
    S.selHeads e h ω + S.soloPart e h ω ≤ 2 * S.selTails e h ω
```

```lean
theorem selHeads_le_one (e : Code) (h : List α) (ω : S.Ω) : S.selHeads e h ω ≤ 1
```

```lean
theorem crowd_le (e : Code) (ω : S.Ω) : S.crowd e ω ≤ Fintype.card S.ι := card_le_univ _
```

```lean
theorem agg_mono {F G : Code → S.Ω → ℝ≥0∞} (hFG : ∀ e ω, F e ω ≤ G e ω) :
    S.agg wt F ≤ S.agg wt G
```

```lean
theorem agg_add (F G : Code → S.Ω → ℝ≥0∞) :
    S.agg wt (fun e ω => F e ω + G e ω) = S.agg wt F + S.agg wt G
```

```lean
theorem agg_const_mul (c : ℝ≥0∞) (F : Code → S.Ω → ℝ≥0∞) :
    S.agg wt (fun e ω => c * F e ω) = c * S.agg wt F
```

```lean
/-- **Transporting mass along an injective computable transformation of tests.** -/
theorem agg_map_le {g : Code → Code} (hg : Function.Injective g) {c : ℕ}
    (hc : ∀ e, 2⁻¹ ^ c * wt e ≤ wt (g e)) {k : ℝ≥0∞} {F G : Code → S.Ω → ℝ≥0∞}
    (hFG : ∀ e ω, k * F e ω ≤ G (g e) ω) : 2⁻¹ ^ c * (k * S.agg wt F) ≤ S.agg wt G
```

```lean
theorem mass_headsA (hex : S.Exclusive h) :
    S.mass wt ⟨.H, .A⟩ h = 4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω
```

```lean
theorem mass_headsB (hex : S.Exclusive h) : S.mass wt ⟨.H, .B⟩ h = 0
```

```lean
theorem mass_tails (hex : S.Exclusive h) (s : Side) :
    S.mass wt ⟨.T, s⟩ h = 4⁻¹ * S.agg wt fun e ω => S.selTails e h ω
```

```lean
theorem headsMass_eq (hex : S.Exclusive h) :
    S.headsMass wt h = 4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω
```

```lean
theorem tailsMass_eq (hex : S.Exclusive h) :
    S.tailsMass wt h = 2⁻¹ * S.agg wt fun e ω => S.selTails e h ω
```

```lean
/-- **The tails mass falls short of twice the heads mass by exactly the pair mass.** -/
theorem tailsMass_add_pairMass (hex : S.Exclusive h) :
    S.tailsMass wt h + S.pairMass wt h = 2 * S.headsMass wt h
```

```lean
theorem tailsMass_le_two_mul_headsMass (hex : S.Exclusive h) :
    S.tailsMass wt h ≤ 2 * S.headsMass wt h
```

```lean
theorem headsMass_le_tailsMass (hex : S.Exclusive h) : S.headsMass wt h ≤ S.tailsMass wt h
```

```lean
theorem agg_selHeads_le : (S.agg wt fun e ω => S.selHeads e h ω) ≤ ∑' e, wt e
```

```lean
theorem headsMass_ne_top (hex : S.Exclusive h) (hwt : ∑' e, wt e ≠ ⊤) :
    S.headsMass wt h ≠ ⊤
```

```lean
theorem headsMass_ne_zero (hex : S.Exclusive h) (hw : wt e ≠ 0) (hμ : S.μ ω ≠ 0)
    (ho : S.Own e h ω) : S.headsMass wt h ≠ 0
```

```lean
/-- Every mixture of content-test bridges is at least a thirder. -/
theorem third_le_cred (hex : S.Exclusive h) (h0 : S.headsMass wt h ≠ 0)
    (hT : S.headsMass wt h ≠ ⊤) : 3⁻¹ ≤ S.cred wt h
```

```lean
/-- Every mixture of content-test bridges is at most a halfer. -/
theorem cred_le_half (hex : S.Exclusive h) : S.cred wt h ≤ 2⁻¹
```

```lean
/-- **The credence is `1/(3 - s)`, where `s` is the share of the pair mass in the heads mass**:
it is at most `1/(3 - ε)` exactly when the pair mass is at most `ε` times the heads mass. -/
theorem cred_le_iff_pairMass_le (hex : S.Exclusive h) (hT : S.headsMass wt h ≠ ⊤) {ε : ℝ≥0∞}
    (hε : ε ≤ 2) : S.cred wt h ≤ (3 - ε)⁻¹ ↔ S.pairMass wt h ≤ ε * S.headsMass wt h
```

```lean
/-- **A decidable class containing the other subject's lives keeps the pair mass up.** For
invariant weights and a computable class `b`, there is a constant `c`, depending only on the
weights and on `b`, such that in every scenario in which all of `B`'s lives are in the class,
the pair mass is at least `2^{-c} / ((m+1)(m+2))` times twice the heads mass, `m` being the number
of bystanders. -/
theorem exists_le_pairMass {wt : Code → ℝ≥0∞} (hwt : Invariant wt) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .B) = true) →
      2⁻¹ ^ c * ((((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ *
        (2 * S.headsMass wt h)) ≤ S.pairMass wt h
```

```lean
/-- **A decidable label separating the subjects keeps the solo mass up.** For invariant weights
and a computable class `b`, there is a constant `c`, depending only on the weights and on `b`,
such that in every scenario in which the class contains all of `A`'s lives and none of `B`'s,
the tails mass is at least `1 + 2^{-c}` times the heads mass. -/
theorem exists_mul_headsMass_le_tailsMass {wt : Code → ℝ≥0∞} (hwt : Invariant wt)
    {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .A) = true) → (∀ ω, b (S.subject ω .B) = false) →
      (1 + 2⁻¹ ^ c) * S.headsMass wt h ≤ S.tailsMass wt h
```

```lean
theorem accepts_zero (x : List α) : Accepts Code.zero x := eval_zero _
```

```lean
/-- Every computable class of lives is the acceptance set of a test. -/
theorem exists_code_accepts {b : List α → Bool} (hb : Computable b) :
    ∃ e : Code, ∀ x, Accepts e x ↔ b x = true
```

```lean
theorem tsum_testWeight_le_one (U : MonoMachine Code) : ∑' e, testWeight U e ≤ 1
```

```lean
theorem tsum_testWeight_ne_top (U : MonoMachine Code) : ∑' e, testWeight U e ≠ ⊤
```

```lean
/-- Under a universal machine every test has weight `2^{-c}` for some finite `c`. -/
theorem exists_testWeight_eq {U : MonoMachine Code} (hU : Universal U) (e : Code) :
    ∃ c : ℕ, testWeight U e = 2⁻¹ ^ c
```

```lean
theorem testWeight_ne_zero {U : MonoMachine Code} (hU : Universal U) (e : Code) :
    testWeight U e ≠ 0
```

```lean
/-- Subject `A` sees the history `h` with positive probability. -/
def Possible (h : List α) : Prop := ∃ ω, S.μ ω ≠ 0 ∧ h <+: S.subject ω .A
```

```lean
theorem headsMass_testWeight_ne_zero {U : MonoMachine Code} (hU : Universal U)
    (hex : S.Exclusive h) (hp : S.Possible h) : S.headsMass (testWeight U) h ≠ 0
```

```lean
/-- **A test that accepts exactly the two subjects carries its whole weight into the pair
mass.** If `eS` accepts every life of `B`, every life of `A` that begins with `h`, and no
bystander, then the pair mass is at least `wt eS` times the heads mass, for any weights of total
at most `1`. -/
theorem mul_headsMass_le_pairMass (hex : S.Exclusive h) (hwt : ∑' e, wt e ≤ 1) {eS : Code}
    (hA : ∀ ω, h <+: S.subject ω .A → Accepts eS (S.subject ω .A))
    (hB : ∀ ω, Accepts eS (S.subject ω .B)) (hO : ∀ ω i, ¬Accepts eS (S.other ω i)) :
    wt eS * S.headsMass wt h ≤ S.pairMass wt h
```

```lean
/-- **Between a third and a half.** For evidence exclusive to subject `A`, the universal mixture
of content-test bridges gives heads a credence in `[1/3, 1/2]`. -/
theorem third_le_cred_and_cred_le_half (hU : Universal U) (S : Scenario α) {h : List α}
    (hex : S.Exclusive h) (hp : S.Possible h) :
    3⁻¹ ≤ S.cred (testWeight U) h ∧ S.cred (testWeight U) h ≤ 2⁻¹
```

```lean
/-- **A cheap description of the pair keeps the credence above a third, in any crowd.** For a
computable class `b` of lives there is a constant `c` (the complexity of a test for `b`) such
that in every scenario in which `b` contains all lives of both subjects and no life of a
bystander, the credence is at least `1/(3 - 2^{-c})`. -/
theorem exists_inv_le_cred_of_subjectClass (hU : Universal U) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h →
      (∀ ω s, b (S.subject ω s) = true) → (∀ ω i, b (S.other ω i) = false) →
      (3 - 2⁻¹ ^ c)⁻¹ ≤ S.cred (testWeight U) h
```

```lean
/-- **A cheap description of the other subject keeps the credence above a third.** For a
computable class `b` of lives there is a constant `c`, depending only on `U` and `b`, such that
in every scenario in which `b` contains all of `B`'s lives, the credence is at least
`1/(3 - 2 · 2^{-c}/((m+1)(m+2)))`, `m` being the number of bystanders. -/
theorem exists_inv_le_cred_of_class (hU : Universal U) {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h →
      (∀ ω, b (S.subject ω .B) = true) →
      (3 - 2 * (2⁻¹ ^ c *
        (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹))⁻¹ ≤
        S.cred (testWeight U) h
```

```lean
/-- **A cheap label keeps the credence below a half.** For a computable class `b` of lives there
is a constant `c`, depending only on `U` and `b`, such that in every scenario in which `b`
contains all of `A`'s lives and none of `B`'s, the credence is at most `1/(2 + 2^{-c})`. -/
theorem exists_cred_le_of_label (hU : Universal U) {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .A) = true) → (∀ ω, b (S.subject ω .B) = false) →
      S.cred (testWeight U) h ≤ (2 + 2⁻¹ ^ c)⁻¹
```

```lean
/-- **Never exactly a thirder.** -/
theorem third_lt_cred (hU : Universal U) (S : Scenario α) {h : List α} (hex : S.Exclusive h)
    (hp : S.Possible h) : 3⁻¹ < S.cred (testWeight U) h
```

```lean
/-- **The thirder limit is exactly the vanishing of the pair mass.** -/
theorem cred_le_iff_pairMass_le (S : Scenario α) {h : List α} (hex : S.Exclusive h)
    {ε : ℝ≥0∞} (hε : ε ≤ 2) :
    S.cred (testWeight U) h ≤ (3 - ε)⁻¹ ↔
      S.pairMass (testWeight U) h ≤ ε * S.headsMass (testWeight U) h
```

```lean
theorem inv_sub_lt_inv_sub {x y : ℝ≥0∞} (hxy : x < y) (hy : y ≤ 2) :
    (3 - x)⁻¹ < (3 - y)⁻¹
```

```lean
/-- The scenario in which subject `A` lives `a`, subject `B` is the `j`-th member of a pool of
`m + 1` observers, and the other `m` members of the pool are bystanders. -/
abbrev crowdScenario (j : Fin (m + 1)) : Scenario α where
  Ω := Ω
  μ := μ
  sum_μ := hμ
  ι := Fin m
  subject ω s := match s with
    | .A => a ω
    | .B => pool ω j
  other ω i := pool ω (j.succAbove i)
```

```lean
theorem crowdScenario_exclusive (hex : ∀ ω i, ¬h <+: pool ω i) (j : Fin (m + 1)) :
    (crowdScenario μ hμ a pool j).Exclusive h := fun ω => ⟨hex ω j, fun _ => hex ω _⟩
```

```lean
theorem card_filter_succAbove (P : Fin (m + 1) → Prop) [DecidablePred P] (j : Fin (m + 1)) :
    #(univ.filter P) =
      (if P j then 1 else 0) + #(univ.filter fun i : Fin m => P (j.succAbove i))
```

```lean
/-- For one test and one outcome, the pair parts of the `m + 1` candidates for `B` add up to at
most the tails selection mass (which does not depend on the candidate). -/
theorem sum_pairPart_crowd_le (e : Code) (h : List α) (ω : Ω) (j₀ : Fin (m + 1)) :
    ∑ j, (crowdScenario μ hμ a pool j).pairPart e h ω ≤
      (crowdScenario μ hμ a pool j₀).selTails e h ω
```

```lean
/-- **The pair masses of all candidates add up to at most one tails mass.** -/
theorem sum_pairMass_crowd_le (hex : ∀ ω i, ¬h <+: pool ω i) (j₀ : Fin (m + 1)) :
    ∑ j, (crowdScenario μ hμ a pool j).pairMass wt h ≤
      (crowdScenario μ hμ a pool j₀).tailsMass wt h
```

```lean
/-- **Some member of the crowd is at most a `2/(m+1)` sibling**, for any weights. -/
theorem exists_crowd_pairMass_le (hex : ∀ ω i, ¬h <+: pool ω i) :
    ∃ j, ((m + 1 : ℕ) : ℝ≥0∞) * (crowdScenario μ hμ a pool j).pairMass wt h ≤
      2 * (crowdScenario μ hμ a pool j).headsMass wt h
```

```lean
/-- **In a crowd, somebody's sibling is nearly a thirder.** Whatever the lives are, for at
least one member `j` of the pool, the universal mixture gives the `A`-subject whose possible
sibling is `j` a credence of at most `1/(3 - 2/(m+1))` in heads. -/
theorem exists_crowd_cred_le (U : MonoMachine Code) (hex : ∀ ω i, ¬h <+: pool ω i) :
    ∃ j, (crowdScenario μ hμ a pool j).cred (testWeight U) h ≤
      (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹
```

```lean
/-- **A marked pair against an unmarked crowd member.** Fix a computable class `b` of lives, of test complexity
`c`. Let `B` be any scenario in which `b` contains the lives of both subjects and of no
bystander (for instance "the stream starts with a room label"). In any crowd scenario whose pool has
more than `2 · 2^c` members, some member `j` is such that the subject whose possible sibling is
`j` gives heads strictly less credence than `B`'s subject does. -/
theorem exists_crowd_cred_lt_cred {U : MonoMachine Code} (hU : Universal U) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (B : Scenario α) (hB : List α), B.Exclusive hB → B.Possible hB →
      (∀ ω s, b (B.subject ω s) = true) → (∀ ω i, b (B.other ω i) = false) →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ≥0∞) (hμ : ∑ ω, μ ω = 1) (m : ℕ) (a : Ω → List α)
        (pool : Ω → Fin (m + 1) → List α) (h : List α), (∀ ω i, ¬h <+: pool ω i) →
        2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
        ∃ j, (crowdScenario μ hμ a pool j).cred (testWeight U) h < B.cred (testWeight U) hB
```

```lean
/-- The total stream weight of a history under the mixture of all test bridges. -/
noncomputable def streamWeight (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ := ∑ w, S.mass wt w h
```

```lean
theorem selMass_le_one (e : Code) (w : World) (ω : S.Ω) (h : List α) :
    S.selMass e w ω h ≤ 1
```

```lean
theorem sum_selMass_append_le (e : Code) (w : World) (ω : S.Ω) (h : List α) (s : Finset α) :
    ∑ x ∈ s, S.selMass e w ω (h ++ [x]) ≤ S.selMass e w ω h
```

```lean
theorem streamWeight_nil_le (hwt : ∑' e, wt e ≤ 1) : S.streamWeight wt [] ≤ 1
```

```lean
theorem sum_streamWeight_append_le (h : List α) (s : Finset α) :
    ∑ x ∈ s, S.streamWeight wt (h ++ [x]) ≤ S.streamWeight wt h
```

```lean
/-- **The mixture of all test bridges is a semimeasure on streams**, for any weights of total at
most `1`. -/
theorem isSemimeasure_streamWeight (hwt : ∑' e, wt e ≤ 1) :
    SOA.Stream.IsSemimeasure (S.streamWeight wt)
```

```lean
/-- The credence in heads is the share of the heads worlds in the stream weight. -/
theorem cred_eq (wt : Code → ℝ≥0∞) (h : List α) :
    S.cred wt h = S.headsMass wt h / S.streamWeight wt h
```

```lean
/-- A mixture supported on tests that reject every life of `B` is at most a thirder: the strict
inequality of `third_lt_cred` needs the universal prior. -/
theorem cred_le_third_of_forall_not_accepts {S : Scenario α} {h : List α}
    (hex : S.Exclusive h) (hT : S.headsMass wt h ≠ ⊤)
    (hsupp : ∀ e, wt e ≠ 0 → ∀ ω, ¬Accepts e (S.subject ω .B)) : S.cred wt h ≤ 3⁻¹
```

```lean
/-- The class "the stream starts with a letter below `n`" is computable. -/
theorem computable_headI_lt (n : ℕ) : Computable fun x : List ℕ => decide (x.headI < n)
```

```lean
theorem sum_bool_inv_two : ∑ _ω : Bool, (2 : ℝ≥0∞)⁻¹ = 1
```

```lean
/-- **Early-label Beauty** (§1.8) with stochastic, branching shared experiences. The copy in
room `r` sees its label (`0` for `A`, `1` for `B`) and then the validating experiences
`[2, 3]` or `[2, 4]`, a fair branching common to both copies. One bystander (label `9`) has the
same experiences. -/
noncomputable def earlyBeauty : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Unit
  subject ω s := (match s with | .A => 0 | .B => 1) :: [2, if ω then 3 else 4]
  other ω _ := 9 :: [2, if ω then 3 else 4]
```

```lean
theorem earlyBeauty_exclusive : earlyBeauty.Exclusive [0, 2]
```

```lean
theorem earlyBeauty_possible : earlyBeauty.Possible [0, 2]
```

```lean
/-- **Early-label Beauty is strictly between the thirder and the halfer**, for every universal
machine: the cheap pair test ("starts with a room label") and the cheap solo test ("starts with
label `A`") both carry weight. The constants are machine constants; no bound on them is
proved. -/
theorem earlyBeauty_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ, (3 - 2⁻¹ ^ c₁)⁻¹ ≤ earlyBeauty.cred (testWeight U) [0, 2] ∧
      earlyBeauty.cred (testWeight U) [0, 2] ≤ (2 + 2⁻¹ ^ c₂)⁻¹
```

```lean
/-- Early-label Beauty is neither a thirder nor a halfer under any universal machine. -/
theorem earlyBeauty_third_lt_cred_and_cred_lt_half {U : MonoMachine Code} (hU : Universal U) :
    3⁻¹ < earlyBeauty.cred (testWeight U) [0, 2] ∧
      earlyBeauty.cred (testWeight U) [0, 2] < 2⁻¹
```

```lean
/-- **Negative test: universality is needed for the strict thirder bound.** A weighting
concentrated on one address test ("starts with label `A`") makes early-label Beauty exactly a
thirder, against `third_lt_cred`. -/
theorem exists_earlyBeauty_cred_eq_third :
    ∃ wt : Code → ℝ≥0∞, ∑' e, wt e ≤ 1 ∧ earlyBeauty.cred wt [0, 2] = 3⁻¹
```

```lean
/-- **An unmarked crowd.** Subject `A`'s life is `[0, 5, 7]` or `[0, 5, 8]` (a fair
branching); subject `B` is one of a pool of `m + 1` observers with lives `[i % 2, 6 + i]`: the
even ones share the prefix `[0]` with `A`, the odd ones do not. Nothing marks the pair `{A, j}`
among the pool. This is not a model of the Sailor's children, who share a father and a story
(compare `markedSailor`). -/
noncomputable abbrev unmarkedCrowd (m : ℕ) (j : Fin (m + 1)) : Scenario ℕ :=
  crowdScenario (Ω := Bool) (fun _ => 2⁻¹) sum_bool_inv_two
    (fun ω => [0, 5, if ω then 7 else 8]) (fun _ i => [(i : ℕ) % 2, 6 + i]) j
```

```lean
theorem unmarkedCrowd_exclusive (m : ℕ) (i : Fin (m + 1)) :
    ¬[0, 5] <+: [(i : ℕ) % 2, 6 + i]
```

```lean
theorem unmarkedCrowd_possible (m : ℕ) (j : Fin (m + 1)) : (unmarkedCrowd m j).Possible [0, 5]
```

```lean
/-- In the unmarked crowd, for some candidate `j` (the one of least pair mass) the credence is
at most `1/(3 - 2/(m+1))`, and nobody is a thirder exactly. -/
theorem unmarkedCrowd_cred {U : MonoMachine Code} (hU : Universal U) (m : ℕ) :
    ∃ j, 3⁻¹ < (unmarkedCrowd m j).cred (testWeight U) [0, 5] ∧
      (unmarkedCrowd m j).cred (testWeight U) [0, 5] ≤ (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹
```

```lean
/-- For every universal machine there is a crowd size beyond which some candidate `j` of the
unmarked crowd has strictly less credence in heads than early-label Beauty has. The roles can be
exchanged (`beautyCrowd_cred_lt_markedSailor_cred`). -/
theorem unmarkedCrowd_cred_lt_earlyBeauty_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c : ℕ, ∀ m : ℕ, 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
      ∃ j, (unmarkedCrowd m j).cred (testWeight U) [0, 5] <
        earlyBeauty.cred (testWeight U) [0, 2]
```

```lean
/-- The crowd-size hypothesis of `unmarkedCrowd_cred_lt_earlyBeauty_cred` is met by
`m + 1 = 2 ^ (c + 2)`. -/
theorem two_mul_inv_lt (c : ℕ) :
    2 * (((2 ^ (c + 2) - 1 + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c
```

```lean
/-- **A marked Sailor's child.** The Amsterdam child lives `[0, 5, 7]` or `[0, 5, 8]`, the
Boston child `[1, 60, 61, 62]` (other symbols, another length, independent of `ω`); both lives
start with a symbol below `2` ("child of this sailor"). The bystander `[9, 5, 7|8]` shares the
Amsterdam child's experiences and not the mark. -/
noncomputable def markedSailor : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Unit
  subject ω s := match s with
    | .A => [0, 5, if ω then 7 else 8]
    | .B => [1, 60, 61, 62]
  other ω _ := [9, 5, if ω then 7 else 8]
```

```lean
theorem markedSailor_exclusive : markedSailor.Exclusive [0, 5]
```

```lean
theorem markedSailor_possible : markedSailor.Possible [0, 5]
```

```lean
/-- **The marked Sailor's child has early-label Beauty's interval, with the same constants.** -/
theorem markedSailor_same_interval {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ,
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ earlyBeauty.cred (testWeight U) [0, 2] ∧
        earlyBeauty.cred (testWeight U) [0, 2] ≤ (2 + 2⁻¹ ^ c₂)⁻¹) ∧
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ markedSailor.cred (testWeight U) [0, 5] ∧
        markedSailor.cred (testWeight U) [0, 5] ≤ (2 + 2⁻¹ ^ c₂)⁻¹)
```

```lean
/-- **Early-label Beauty in a crowd.** Copy `A` lives `[0, 2, 3|4]`; the possible copy is one of
the `m + 1` occupants of rooms `1, …, m + 1`, all with the same experiences. Every candidate's
life is `A`'s with the first symbol replaced. -/
noncomputable abbrev beautyCrowd (m : ℕ) (j : Fin (m + 1)) : Scenario ℕ :=
  crowdScenario (Ω := Bool) (fun _ => 2⁻¹) sum_bool_inv_two
    (fun ω => [0, 2, if ω then 3 else 4]) (fun ω i => [(i : ℕ) + 1, 2, if ω then 3 else 4]) j
```

```lean
theorem beautyCrowd_exclusive (m : ℕ) (ω : Bool) (i : Fin (m + 1)) :
    ¬[0, 2] <+: [(i : ℕ) + 1, 2, if ω then 3 else 4]
```

```lean
/-- The crowd bound holds verbatim for Beauty in a crowd. -/
theorem beautyCrowd_cred (U : MonoMachine Code) (m : ℕ) :
    ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] ≤ (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹
```

```lean
/-- **Negative test: the comparison reverses.** With the roles exchanged in
`exists_crowd_cred_lt_cred`, some crowd Beauty has strictly less credence in heads than the
marked Sailor's child. -/
theorem beautyCrowd_cred_lt_markedSailor_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c : ℕ, ∀ m : ℕ, 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
      ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] <
        markedSailor.cred (testWeight U) [0, 5]
```

```lean
/-- **Late-label Beauty** (§1.6): both copies see `2`, then `3` or `4`, then their label. No
bystander. -/
noncomputable def lateBeauty : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Empty
  subject ω s := [2, if ω then 3 else 4, match s with | .A => 0 | .B => 1]
  other _ i := i.elim
```

```lean
/-- The class "the third letter is below `n`" is computable. -/
theorem computable_getD_two_lt (n : ℕ) : Computable fun x : List ℕ => decide (x.getD 2 7 < n)
```

```lean
theorem lateBeauty_exclusive : lateBeauty.Exclusive [2, 3, 0]
```

```lean
/-- After the label, late-label Beauty has the two-sided bound of `earlyBeauty_cred`. -/
theorem lateBeauty_cred_after {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ, (3 - 2⁻¹ ^ c₁)⁻¹ ≤ lateBeauty.cred (testWeight U) [2, 3, 0] ∧
      lateBeauty.cred (testWeight U) [2, 3, 0] ≤ (2 + 2⁻¹ ^ c₂)⁻¹
```

```lean
/-- **Negative test: before the label, a content test can still be a thirder.** The evidence
`[2]` is shared by both copies. The test "my label will be `0`" reads the complete life, so its
bridge is silent in the heads world where only `B` exists; a weighting concentrated on it gives
heads the credence `1/3`. -/
theorem lateBeauty_cred_before_eq_third :
    ∃ wt : Code → ℝ≥0∞, ∑' e, wt e ≤ 1 ∧ lateBeauty.cred wt [2] = 3⁻¹
```

```lean
/-- Uniform selection among the present subjects whose place is in `t`, outputting the selected
stream; silent if there is none. `sSel S t w ω h` is the probability that the output begins
with `h`. -/
noncomputable def sSel (S : Scenario α) (t : Side → Bool) (w : World) (ω : S.Ω) (h : List α) :
    ℝ≥0∞ :=
  (#(univ.filter fun s : Side => ((w.coin = .T ∨ w.aux = s) ∧ t s = true) ∧ h <+: S.subject ω s) :
    ℝ≥0∞) / #(univ.filter fun s : Side => (w.coin = .T ∨ w.aux = s) ∧ t s = true)
```

```lean
/-- The stream weight of `h` in the world `w` under the stream-blind bridge `t`. -/
noncomputable def sRho (S : Scenario α) (t : Side → Bool) (w : World) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * sSel S t w ω h
```

```lean
/-- The probability that subject `A`'s life begins with `h`. -/
noncomputable def ell (S : Scenario α) (h : List α) : ℝ≥0∞ :=
  ∑ ω, S.μ ω * (if h <+: S.subject ω .A then 1 else 0)
```

```lean
/-- The stream-blind census over the two subjects (SSA with the minimal reference class). -/
def pairT : Side → Bool := fun _ => true
```

```lean
/-- The stream-blind address of subject `A`, silent if `A` does not exist (SIA). -/
def addrT : Side → Bool := fun s => decide (s = .A)
```

```lean
/-- Heads mass of the mixture `W · address + W' · subject census`. -/
noncomputable def sHeads (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.H, .A⟩ h + sRho S addrT ⟨.H, .B⟩ h) +
    W' * (sRho S pairT ⟨.H, .A⟩ h + sRho S pairT ⟨.H, .B⟩ h)
```

```lean
/-- Tails mass of the mixture `W · address + W' · subject census`. -/
noncomputable def sTails (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.T, .A⟩ h + sRho S addrT ⟨.T, .B⟩ h) +
    W' * (sRho S pairT ⟨.T, .A⟩ h + sRho S pairT ⟨.T, .B⟩ h)
```

```lean
/-- Credence in heads of the mixture `W · address + W' · subject census`. -/
noncomputable def sCred (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  sHeads S W W' h / (sHeads S W W' h + sTails S W W' h)
```

```lean
theorem card_filter_side (P : Side → Prop) [DecidablePred P] :
    #(univ.filter P) = (if P .A then 1 else 0) + (if P .B then 1 else 0)
```

```lean
theorem sSel_pairT (hex : S.Exclusive h) (ω : S.Ω) :
    sSel S pairT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S pairT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S pairT ⟨.T, s⟩ ω h = 2⁻¹ * (if h <+: S.subject ω .A then 1 else 0))
```

```lean
theorem sSel_addrT (ω : S.Ω) :
    sSel S addrT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S addrT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S addrT ⟨.T, s⟩ ω h = (if h <+: S.subject ω .A then 1 else 0))
```

```lean
/-- The heads mass depends on the scenario only through `ell`. -/
theorem sHeads_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sHeads S W W' h = (W + W') * (4⁻¹ * ell S h)
```

```lean
/-- The tails mass depends on the scenario only through `ell`. -/
theorem sTails_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sTails S W W' h = (2 * W + W') * (4⁻¹ * ell S h)
```

```lean
/-- **Stream-blind bridges give the same credence in any two scenarios with the same `ell`**,
whatever the lives, the bystanders and the weights. -/
theorem sCred_eq_of_ell_eq {S' : Scenario α} {h' : List α} (hex : S.Exclusive h)
    (hex' : S'.Exclusive h') (hl : ell S h = ell S' h') (W W' : ℝ≥0∞) :
    sCred S W W' h = sCred S' W W' h'
```

```lean
theorem ell_earlyBeauty : ell earlyBeauty [0, 2] = 1
```

```lean
theorem ell_unmarkedCrowd (m : ℕ) (j : Fin (m + 1)) : ell (unmarkedCrowd m j) [0, 5] = 1
```

```lean
/-- **Negative test: with stream-blind bridges the collapse persists.** Under the stream-blind
address and subject-census bridges, at any weights, every member of every unmarked crowd has
exactly early-label Beauty's credence. -/
theorem unmarkedCrowd_sCred_eq_earlyBeauty (W W' : ℝ≥0∞) (m : ℕ) (j : Fin (m + 1)) :
    sCred (unmarkedCrowd m j) W W' [0, 5] = sCred earlyBeauty W W' [0, 2]
```

```lean
/-- The stream-blind subject census alone makes every crowd member exactly a halfer: the bound
of `exists_crowd_cred_le` is a property of content tests. -/
theorem unmarkedCrowd_sCred_census (m : ℕ) (j : Fin (m + 1)) :
    sCred (unmarkedCrowd m j) 0 1 [0, 5] = 2⁻¹
```


## `SOA/Problems/Duplication.lean`

```lean
/-- The stages of Sleeping Beauty with duplication. -/
inductive Stage
  /-- Beauty on Sunday, before the coin and the fork. -/
  | sun
  /-- The copy who wakes on Monday in room `r`, not yet told the room. -/
  | mon (r : Side)
  /-- The same copy on Tuesday, told her room. -/
  | tue (r : Side)
  deriving DecidableEq
```

```lean
/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- Waking on Monday in an unlabelled room. -/
  | wake
  /-- Being told the room. -/
  | room (r : Side)
  deriving DecidableEq
```

```lean
/-- Both copies continue Sunday's Beauty, in body and in memory: a fork. -/
def lineage : Lineage Stage where
  parent
    | .sun => none
    | .mon _ => some .sun
    | .tue r => some (.mon r)
  rank
    | .sun => 0
    | .mon _ => 1
    | .tue _ => 2
  rank_lt := by
    rintro (_ | r | r) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp
```

```lean
/-- Heads: only the room-`A` copy. Tails: both. Sunday's Beauty exists either way. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .mon .A, .tue .A}
  | .T => univ
```

```lean
/-- Sleeping Beauty with duplication (Armstrong §2.2). -/
def dup : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body _ := lineage
  memory _ := lineage
  obs _
    | .sun => .sunday
    | .mon _ => .wake
    | .tue r => .room r
```

```lean
/-- Sunday's history. -/
abbrev hSun : List Obs := [.sunday]
```

```lean
/-- Monday's history: awake, room not yet known. -/
abbrev hMon : List Obs := [.sunday, .wake]
```

```lean
/-- Tuesday's history in room `r`. -/
abbrev hTue (r : Side) : List Obs := [.sunday, .wake, .room r]
```

```lean
/-- The weight of the heads stream. -/
abbrev hA (b : Bridge Coin Stage) : ℚ := b.sel .H (.tue .A)
```

```lean
/-- The weight of the tails stream of the room-`A` copy. -/
abbrev tA (b : Bridge Coin Stage) : ℚ := b.sel .T (.tue .A)
```

```lean
/-- The weight of the tails stream of the room-`B` copy. -/
abbrev tB (b : Bridge Coin Stage) : ℚ := b.sel .T (.tue .B)
```

```lean
theorem threads_heads : threads dup dup.memory .H = {.tue .A}
```

```lean
theorem threads_tails : threads dup dup.memory .T = {.tue .A, .tue .B}
```

```lean
theorem stream_tue (c : Coin) (r : Side) : stream dup dup.memory c (.tue r) = hTue r := rfl
```

```lean
/-- The fork: the Sunday stage is on both tails chains, so the two streams share its history. -/
theorem sun_mem_chain (r : Side) : Stage.sun ∈ (dup.memory .T).chain (.tue r)
```

```lean
theorem prior_eq (c : Coin) : dup.prior c = 1 / 2 := rfl
```

```lean
theorem posOn_iff (b : Bridge Coin Stage) :
    b.PosOn dup dup.memory ↔ 0 < hA b ∧ 0 < tA b ∧ 0 < tB b
```

```lean
theorem rho_sun (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} hSun = 1 / 2 * hA b ∧
      rho dup dup.memory b univ hSun = 1 / 2 * (hA b + tA b + tB b)
```

```lean
theorem rho_tue_A (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} (hTue .A) = 1 / 2 * hA b ∧
      rho dup dup.memory b {.T} (hTue .A) = 1 / 2 * tA b ∧
      rho dup dup.memory b univ (hTue .A) = 1 / 2 * (hA b + tA b)
```

```lean
theorem rho_tue_B (b : Bridge Coin Stage) :
    rho dup dup.memory b {.H} (hTue .B) = 0 ∧
      rho dup dup.memory b {.T} (hTue .B) = 1 / 2 * tB b
```

```lean
/-- Sunday's credence in heads, for every bridge on threads (leaf weights). -/
theorem cred_sun (b : Bridge Coin Stage) :
    cred dup dup.memory b {.H} hSun = hA b / (hA b + tA b + tB b)
```

```lean
/-- Monday's credence is Sunday's for the thread weights of a bridge (a bridge that is sure to
wake); see `credAll_mon_eq_credAll_sun`. -/
theorem cred_mon_eq_cred_sun (b : Bridge Coin Stage) (E : Finset Coin) :
    cred dup dup.memory b E hMon = cred dup dup.memory b E hSun
```

```lean
/-- Tuesday's credence in heads after being told room `A`, for every bridge on threads (leaf
weights). -/
theorem cred_tue_A (b : Bridge Coin Stage) :
    cred dup dup.memory b {.H} (hTue .A) = hA b / (hA b + tA b)
```

```lean
/-- Being told room `B` refutes heads. -/
theorem cred_tue_B (b : Bridge Coin Stage) : cred dup dup.memory b {.H} (hTue .B) = 0
```

```lean
/-- The bridge gives the untossed fair coin its chance on Sunday (the world model, coin
included, was validated on or before Sunday). -/
def Calibrated (b : Bridge Coin Stage) : Prop := cred dup dup.memory b {.H} hSun = 1 / 2
```

```lean
/-- The bridge weighs the two copies equally. -/
def Indifferent (b : Bridge Coin Stage) : Prop := tA b = tB b
```

```lean
theorem calibrated_iff {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory) :
    Calibrated b ↔ hA b = tA b + tB b
```

```lean
/-- **§2.2: a sure-to-wake bridge calibrated on Sunday is a halfer on waking.** -/
theorem cred_mon_of_calibrated {b : Bridge Coin Stage} (hc : Calibrated b) :
    cred dup dup.memory b {.H} hMon = 1 / 2
```

```lean
/-- Monday's joint credence that the coin is `c` and that she will be told room `r`. -/
def cell (b : Bridge Coin Stage) (c : Coin) (r : Side) : ℚ :=
  rho dup dup.memory b {c} (hTue r) / rho dup dup.memory b univ hMon
```

```lean
theorem rho_mon (b : Bridge Coin Stage) :
    rho dup dup.memory b univ hMon = 1 / 2 * (hA b + tA b + tB b)
```

```lean
/-- **Armstrong's numbers**: `1/2` on `(H, A)`, `1/4` on `(T, A)` and on `(T, B)`. -/
theorem cell_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) (hi : Indifferent b) :
    cell b .H .A = 1 / 2 ∧ cell b .T .A = 1 / 4 ∧ cell b .T .B = 1 / 4 ∧ cell b .H .B = 0
```

```lean
/-- A calibrated bridge is more than `1/2` sure of heads once told `A`: Simple Bayes, which
keeps `1/2`, fails after the fork. -/
theorem half_lt_cred_tue_A_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) : 1 / 2 < cred dup dup.memory b {.H} (hTue .A)
```

```lean
/-- With equal weight on the copies, the value after being told `A` is `2/3`. -/
theorem cred_tue_A_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hc : Calibrated b) (hi : Indifferent b) : cred dup dup.memory b {.H} (hTue .A) = 2 / 3
```

```lean
/-- **For a sure-to-wake bridge Monday's credence is Sunday's.** -/
theorem credAll_mon_eq_credAll_sun {b : Bridge Coin Stage} (hb : b.LeafOnly dup dup.memory)
    (E : Finset Coin) : credAll dup dup.memory b E hMon = credAll dup dup.memory b E hSun
```

```lean
theorem census_sel (t : Stage) :
    (census dup dup.memory).sel .H t = 1 ∧ (census dup dup.memory).sel .T t = 1 / 2
```

```lean
theorem posOn_mix {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    (Bridge.mix x y address (census dup dup.memory)).PosOn dup dup.memory
```

```lean
/-- **Among the sure-to-wake mixtures only the pure census is calibrated on Sunday.** The
forward slot bridge is calibrated too (`credAll_forwardAddress`). -/
theorem calibrated_mix_iff {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    Calibrated (Bridge.mix x y address (census dup dup.memory)) ↔ x = 0
```

```lean
/-- The census bridge meets every hypothesis used above. -/
theorem census_calibrated :
    (census dup dup.memory).PosOn dup dup.memory ∧ Calibrated (census dup dup.memory) ∧
      Indifferent (census dup dup.memory)
```

```lean
/-- The problem yields a semimeasure on finite streams: the census bridge's stream weight. -/
theorem isSemimeasure_rho_census :
    IsSemimeasure (rho dup dup.memory (census dup dup.memory) univ)
```

```lean
/-- The backward slot bridge (sure to wake, weight one per copy) gives the untossed fair coin
`1/3` on Sunday. -/
theorem cred_sun_address : cred dup dup.memory address {.H} hSun = 1 / 3
```

```lean
/-- The address bridge after being told `A`: `1/2`. -/
theorem cred_tue_A_address : cred dup dup.memory address {.H} (hTue .A) = 1 / 2
```

```lean
theorem sia_sun : sia dup {.H} hSun = 1 / 2
```

```lean
theorem sia_mon : sia dup {.H} hMon = 1 / 3
```

```lean
/-- **The forward slot bridge**: follow Sunday's Beauty to room `A` or to room `B`; if the room
is empty the stream ends after Sunday. Weight one on each slot: on heads the slot-`B` program
stops at `sun`. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | _, .tue _ => 1
    | _, _ => 0⟩
```

```lean
theorem rhoAll_forwardAddress :
    (rhoAll dup dup.memory forwardAddress {.H} hSun = 1 ∧
      rhoAll dup dup.memory forwardAddress univ hSun = 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hMon = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress univ hMon = 3 / 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress univ (hTue .A) = 1)
```

```lean
/-- **The forward slot bridge is calibrated on Sunday, a thirder on Monday, and at `1/2` after
being told `A`.** -/
theorem credAll_forwardAddress :
    credAll dup dup.memory forwardAddress {.H} hSun = 1 / 2 ∧
      credAll dup dup.memory forwardAddress {.H} hMon = 1 / 3 ∧
      credAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2
```

```lean
/-- On Sunday the forward slot bridge gives waking probability `3/4`: it is not certain of
waking, which is how it escapes `credAll_mon_eq_credAll_sun`. -/
theorem wakingProb_forwardAddress :
    rhoAll dup dup.memory forwardAddress univ hMon /
      rhoAll dup dup.memory forwardAddress univ hSun = 3 / 4
```

```lean
/-- **A bridge that may halt is SIA on both Sunday and Monday.** -/
theorem exists_bridge_eq_sia :
    ∃ b : Bridge Coin Stage, credAll dup dup.memory b {.H} hSun = sia dup {.H} hSun ∧
      credAll dup dup.memory b {.H} hMon = sia dup {.H} hMon
```

```lean
/-- **No sure-to-wake bridge is SIA on both Sunday and Monday.** -/
theorem not_exists_leafOnly_bridge_eq_sia :
    ¬ ∃ b : Bridge Coin Stage, b.LeafOnly dup dup.memory ∧
      credAll dup dup.memory b {.H} hSun = sia dup {.H} hSun ∧
      credAll dup dup.memory b {.H} hMon = sia dup {.H} hMon
```


## `SOA/Problems/ElgaLewis.lean`

```lean
theorem about stream theories in general. `lewis_census`: the census
  bridge satisfies common ground, (5) and (L1) and violates (E1): Lewis's position.
  `not_e7_of_certainFor`: no bridge that is certain on Sunday of waking satisfies (E7).
* **Elga's position is a stream theory**: `elga_forward`. The forward slot bridge
  (`forwardAddress`: follow Sunday's Beauty to the Monday slot or the Tuesday slot, halt if it
  is empty) has `P₋ = θ`, `P = θ / (2 - θ)`, `P₊ = θ` (`forwardRule_values`) and satisfies
  common ground, (5), (E1) and (E7). What it gives up is Elga's own remark that Beauty is
  certain on Sunday that she will be awakened: its Sunday probability of waking is `1 - θ/2`
  (`wakingProb_forward`).
* `elga_count`: SIA over stages (`countRule`; it agrees with `Temporal.sia` at the three
  histories) has the same three values.
* `address_values`: the backward slot bridge (sure to wake, weight one per stream) has Elga's
  `P` and `P₊` and `θ / (2 - θ)` on Sunday.
```

```lean
/-- The stages of Lewis's experiment. -/
inductive Stage
  /-- Sunday, briefed. -/
  | sun
  /-- Monday, just awakened. -/
  | monWake
  /-- Monday, told that it is Monday. -/
  | monTold
  /-- Tuesday, awakened (tails only). -/
  | tueWake
  deriving DecidableEq
```

```lean
/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening during the experiment. -/
  | wake
  /-- Being told that it is Monday. -/
  | monday
  deriving DecidableEq
```

```lean
/-- Physical continuity: `sun → monWake → monTold → tueWake`. -/
def bodyLineage : Lineage Stage where
  parent
    | .sun => none
    | .monWake => some .sun
    | .monTold => some .monWake
    | .tueWake => some .monTold
  rank
    | .sun => 0
    | .monWake => 1
    | .monTold => 2
    | .tueWake => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp
```

```lean
/-- Psychological continuity: Tuesday's Beauty starts from Sunday's memories. -/
def memLineage : Lineage Stage where
  parent
    | .sun => none
    | .monWake => some .sun
    | .monTold => some .monWake
    | .tueWake => some .sun
  rank
    | .sun => 0
    | .monWake => 1
    | .monTold => 2
    | .tueWake => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp
```

```lean
/-- The stages of each world. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .monWake, .monTold}
  | .T => univ
```

```lean
/-- What each stage observes. -/
def obs : Stage → Obs
  | .sun => .sunday
  | .monWake => .wake
  | .monTold => .monday
  | .tueWake => .wake
```

```lean
/-- Lewis's experiment with a coin of chance `θ` for heads. -/
def lewisExp (θ : ℚ) : Experiment Coin Stage Obs where
  prior
    | .H => θ
    | .T => 1 - θ
  stages := stages
  body _ := bodyLineage
  memory _ := memLineage
  obs _ := obs
```

```lean
/-- Sunday's history: the time of `P₋`. -/
abbrev hSun : List Obs := [.sunday]
```

```lean
/-- Just awakened: the time of `P`. -/
abbrev hWake : List Obs := [.sunday, .wake]
```

```lean
/-- Told that it is Monday: the time of `P₊`. -/
abbrev hTold : List Obs := [.sunday, .wake, .monday]
```

```lean
/-- A rule: the credence in a world event at a remembered history. -/
abbrev Rule := Finset Coin → List Obs → ℚ
```

```lean
/-- The centred possibilities compatible with an awakening. -/
inductive Centre
  /-- Heads and it is Monday. -/
  | H1
  /-- Tails and it is Monday. -/
  | T1
  /-- Tails and it is Tuesday. -/
  | T2
  deriving DecidableEq
```

```lean
theorem prior_heads : (lewisExp θ).prior .H = θ := rfl
```

```lean
theorem prior_tails : (lewisExp θ).prior .T = 1 - θ := rfl
```

```lean
/-- (5): on Sunday the credence in heads is the chance. -/
def SundayPP (R : Rule) : Prop := R {.H} hSun = θ
```

```lean
/-- (1)–(4): on waking the rule is a regular centred credence `P` with `P(T1) = P(T2)`, and
being told "Monday" conditions it on `H1 ∨ T1`. -/
structure CommonGround (R : Rule) (P : Centre → ℚ) : Prop where
  /-- `P` is regular. -/
  pos : ∀ c, 0 < P c
  /-- `P` is a probability. -/
  sum_eq_one : P .H1 + P .T1 + P .T2 = 1
  /-- (1): Elga's restricted indifference. -/
  indifference : P .T1 = P .T2
  /-- (4): `P(HEADS) = P(H1)`. -/
  waking : R {.H} hWake = P .H1
  /-- (2), (3): `P₊(HEADS) = P(H1) / (P(H1) + P(T1))`. -/
  told : R {.H} hTold = P .H1 / (P .H1 + P .T1)
```

```lean
/-- **Lewis's (L1) as a principle**: evidence that was certain to arrive, centred or not,
changes no credence about the world. -/
def L1 (R : Rule) : Prop :=
  ∀ E h a, Certain (lewisExp θ) (lewisExp θ).memory h a → R E (h ++ [a]) = R E h
```

```lean
/-- **Elga's (E1)**: told that it is Monday, with the toss still to come, the credence in
heads is its chance. -/
def E1 (R : Rule) : Prop := R {.H} hTold = θ
```

```lean
/-- "It is Monday" is relevant to HEADS: learning it changes the credence. -/
def MondayRelevant (R : Rule) : Prop := R {.H} hTold ≠ R {.H} hWake
```

```lean
/-- Lewis's Principal Principle with its proviso: (E1) holds unless the evidence that it is
Monday is itself relevant to the outcome. -/
def E1Proviso (R : Rule) : Prop := ¬ MondayRelevant R → E1 θ R
```

```lean
/-- **Elga's (E7)**: the credence in heads changed between Sunday and waking. -/
def E7 (R : Rule) : Prop := R {.H} hWake ≠ R {.H} hSun
```

```lean
theorem threads_memory (c : Coin) :
    threads (lewisExp θ) (lewisExp θ).memory c =
      match c with
      | .H => {.monTold}
      | .T => {.monTold, .tueWake}
```

```lean
theorem stream_memory (c : Coin) :
    stream (lewisExp θ) (lewisExp θ).memory c .monTold = hTold ∧
      stream (lewisExp θ) (lewisExp θ).memory c .tueWake = hWake := ⟨rfl, rfl⟩
```

```lean
/-- (6): waking is certain. Between `P₋` and `P` Beauty gains only evidence she was sure to
gain. -/
theorem certain_wake : Certain (lewisExp θ) (lewisExp θ).memory hSun .wake
```

```lean
/-- Being told "Monday" is not certain: Tuesday's stream never gets it. -/
theorem not_certain_monday : ¬ Certain (lewisExp θ) (lewisExp θ).memory hWake .monday
```

```lean
/-- (L1) says in particular that waking does not change the credence in heads. -/
theorem L1.waking {R : Rule} (h : L1 θ R) (E : Finset Coin) : R E hWake = R E hSun
```

```lean
/-- **Elga's argument**: (E1) and the common ground give `P(HEADS) = θ / (2 - θ)`. -/
theorem elga_argument (h1 : θ < 1) (cg : CommonGround R P) (e1 : E1 θ R) :
    R {.H} hWake = θ / (2 - θ)
```

```lean
/-- **Lewis's argument**: (L1), (5) and the common ground give `P(HEADS) = θ` and
`P₊(HEADS) = 2θ / (1 + θ)`. -/
theorem lewis_argument (h0 : 0 < θ) (cg : CommonGround R P) (pp : SundayPP θ R) (l1 : L1 θ R) :
    R {.H} hWake = θ ∧ R {.H} hTold = 2 * θ / (1 + θ)
```

```lean
/-- With (5), Elga's argument yields (E7): the credence moved without any uncertain
evidence. -/
theorem e7_of_e1 (h0 : 0 < θ) (h1 : θ < 1) (cg : CommonGround R P) (pp : SundayPP θ R)
    (e1 : E1 θ R) : E7 R
```

```lean
/-- **"His (E7) contradicts my (L1)."** -/
theorem not_l1_of_e7 (e7 : E7 R) : ¬ L1 θ R := fun l1 => e7 (l1.waking θ _)
```

```lean
/-- **"My (L6) contradicts his (E1)."** -/
theorem not_e1_of_l1 (h0 : 0 < θ) (h1 : θ < 1) (cg : CommonGround R P) (pp : SundayPP θ R)
    (l1 : L1 θ R) : ¬ E1 θ R
```

```lean
/-- **The antinomy.** Common ground, (5), (L1) and (E1) have no model, for any coin that is not
a certainty. -/
theorem clash (h0 : 0 < θ) (h1 : θ < 1) :
    ¬ ∃ (R : Rule) (P : Centre → ℚ), CommonGround R P ∧ SundayPP θ R ∧ L1 θ R ∧ E1 θ R
```

```lean
/-- **Both sides agree that "it is Monday" is relevant to HEADS** ((E6), (L7)): this needs only
the common ground. -/
theorem mondayRelevant (cg : CommonGround R P) : MondayRelevant R
```

```lean
/-- The Principal Principle with Lewis's proviso holds vacuously on the common ground. -/
theorem e1Proviso (cg : CommonGround R P) : E1Proviso θ R := fun h => absurd (mondayRelevant cg) h
```

```lean
/-- Elga's jump on being told "Monday". -/
theorem elga_jump (h1 : θ < 1) (cg : CommonGround R P) (e1 : E1 θ R) :
    R {.H} hTold - R {.H} hWake = θ * (1 - θ) / (2 - θ)
```

```lean
/-- Lewis's jump on being told "Monday". -/
theorem lewis_jump (h0 : 0 < θ) (cg : CommonGround R P) (pp : SundayPP θ R) (l1 : L1 θ R) :
    R {.H} hTold - R {.H} hWake = θ * (1 - θ) / (1 + θ)
```

```lean
/-- **The two jumps agree only for a fair coin**, where both are `1/6`. -/
theorem jump_eq_iff (h0 : 0 < θ) (h1 : θ < 1) :
    θ * (1 - θ) / (2 - θ) = θ * (1 - θ) / (1 + θ) ↔ θ = 1 / 2
```

```lean
theorem jump_fair : (1 / 2 : ℚ) * (1 - 1 / 2) / (2 - 1 / 2) = 1 / 6 ∧
    (1 / 2 : ℚ) * (1 - 1 / 2) / (1 + 1 / 2) = 1 / 6
```

```lean
/-- The rule of a bridge on the memory threads. -/
abbrev credRule (b : Bridge Coin Stage) : Rule := cred (lewisExp θ) (lewisExp θ).memory b
```

```lean
/-- Every sure-to-wake bridge satisfies (L1): `cred_append_singleton_of_certain` restated. It
holds because `cred` reads thread weights only; see `elga_forward` for a bridge that may halt. -/
theorem l1_cred (b : Bridge Coin Stage) : L1 θ (credRule θ b)
```

```lean
/-- No sure-to-wake bridge satisfies (E7). -/
theorem not_e7_cred (b : Bridge Coin Stage) : ¬ E7 (credRule θ b)
```

```lean
/-- The weight of the heads stream. -/
abbrev hM (b : Bridge Coin Stage) : ℚ := b.sel .H .monTold
```

```lean
/-- The weight of the tails stream through Monday. -/
abbrev tM (b : Bridge Coin Stage) : ℚ := b.sel .T .monTold
```

```lean
/-- The weight of the tails stream of Tuesday's awakening. -/
abbrev tT (b : Bridge Coin Stage) : ℚ := b.sel .T .tueWake
```

```lean
theorem rho_sun (b : Bridge Coin Stage) :
    rho (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ * hM b ∧
      rho (lewisExp θ) (lewisExp θ).memory b univ hSun =
        θ * hM b + (1 - θ) * (tM b + tT b)
```

```lean
theorem rho_told (b : Bridge Coin Stage) :
    rho (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ * hM b ∧
      rho (lewisExp θ) (lewisExp θ).memory b univ hTold = θ * hM b + (1 - θ) * tM b
```

```lean
/-- `P₋(HEADS)` of a bridge. -/
theorem cred_sun (b : Bridge Coin Stage) :
    credRule θ b {.H} hSun = θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b))
```

```lean
/-- `P(HEADS)` of a bridge: the same. -/
theorem cred_wake (b : Bridge Coin Stage) :
    credRule θ b {.H} hWake = θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b))
```

```lean
/-- `P₊(HEADS)` of a bridge. -/
theorem cred_told (b : Bridge Coin Stage) :
    credRule θ b {.H} hTold = θ * hM b / (θ * hM b + (1 - θ) * tM b)
```

```lean
/-- **A bridge with equal weight on the two tails streams stands on the common ground**: its
centred credence is the normalised weight of the three streams, and (2), (3) are theorems. -/
theorem commonGround_cred {b : Bridge Coin Stage} (h0 : 0 < θ) (h1 : θ < 1) (hH : 0 < hM b)
    (hT : 0 < tM b) (hi : tM b = tT b) :
    CommonGround (credRule θ b) fun c =>
      match c with
      | .H1 => θ * hM b / (θ * hM b + (1 - θ) * (tM b + tT b))
      | .T1 => (1 - θ) * tM b / (θ * hM b + (1 - θ) * (tM b + tT b))
      | .T2 => (1 - θ) * tT b / (θ * hM b + (1 - θ) * (tM b + tT b))
```

```lean
/-- **Lewis's position is the census bridge**: common ground, (5) and (L1) hold and (E1)
fails. -/
theorem lewis_census (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) P) ∧
      SundayPP θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) ∧
      L1 θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory)) ∧
      ¬ E1 θ (credRule θ (census (lewisExp θ) (lewisExp θ).memory))
```

```lean
/-- The backward slot bridge (sure to wake, weight one per stream): `θ / (2 - θ)` on Sunday
and on waking, `θ` after "Monday". It satisfies (E1) and (L1) and violates (5). The forward
slot bridge keeps (5): `forwardRule_values`. -/
theorem address_values :
    credRule θ address {.H} hSun = θ / (2 - θ) ∧ credRule θ address {.H} hWake = θ / (2 - θ) ∧
      credRule θ address {.H} hTold = θ
```

```lean
/-- Among the sure-to-wake mixtures `x • address + y • census` exactly the pure census gives the
coin its chance on Sunday. -/
theorem sundayPP_mix_iff (h0 : 0 < θ) (h1 : θ < 1) {x y : ℚ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    SundayPP θ (credRule θ (Bridge.mix x y address (census (lewisExp θ) (lewisExp θ).memory)))
      ↔ x = 0
```

```lean
/-- The rule that follows Beauty's body and counts every stage that remembers the evidence,
with weight one on each body. In this experiment it is SIA over stages. -/
abbrev countRule : Rule := credC (lewisExp θ) (lewisExp θ).body .count address
```

```lean
theorem threads_body (c : Coin) :
    threads (lewisExp θ) (lewisExp θ).body c =
      match c with
      | .H => {.monTold}
      | .T => {.tueWake}
```

```lean
theorem countRule_values (h1 : θ < 1) :
    countRule θ {.H} hSun = θ ∧ countRule θ {.H} hWake = θ / (2 - θ) ∧
      countRule θ {.H} hTold = θ
```

```lean
/-- Any rule with the values `θ`, `θ / (2 - θ)`, `θ` holds Elga's position: common ground, (5),
(E1) and (E7), and not (L1). -/
theorem elga_of_values (h0 : 0 < θ) (h1 : θ < 1) {R : Rule} (v1 : R {.H} hSun = θ)
    (v2 : R {.H} hWake = θ / (2 - θ)) (v3 : R {.H} hTold = θ) :
    (∃ P, CommonGround R P) ∧ SundayPP θ R ∧ E1 θ R ∧ E7 R ∧ ¬ L1 θ R
```

```lean
/-- **SIA over stages holds Elga's position.** -/
theorem elga_count (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (countRule θ) P) ∧ SundayPP θ (countRule θ) ∧ E1 θ (countRule θ) ∧
      E7 (countRule θ) ∧ ¬ L1 θ (countRule θ)
```

```lean
/-- **The forward slot bridge**: follow Sunday's Beauty to the Monday slot or to the Tuesday
slot; on heads the Tuesday slot is empty and that stream ends after Sunday. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | .H, .monTold => 1
    | .T, .monTold => 1
    | .T, .tueWake => 1
    | _, _ => 0⟩
```

```lean
/-- The rule of the forward slot bridge (`credAll`: the bridge may halt). -/
abbrev forwardRule : Rule := credAll (lewisExp θ) (lewisExp θ).memory forwardAddress
```

```lean
/-- The forward slot bridge's weight in world `c` on streams beginning with `h`; it does not
depend on the chance. -/
def forwardInner (c : Coin) (h : List Obs) : ℚ :=
  ∑ s ∈ stages c,
    if h <+: stream (lewisExp 0) (lewisExp 0).memory c s then forwardAddress.sel c s else 0
```

```lean
theorem rhoAll_forwardAddress (E : Finset Coin) (h : List Obs) :
    rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress E h =
      ∑ c ∈ E, (lewisExp θ).prior c * forwardInner c h := rfl
```

```lean
theorem forwardInner_values :
    (forwardInner .H hSun = 2 ∧ forwardInner .T hSun = 2) ∧
      (forwardInner .H hWake = 1 ∧ forwardInner .T hWake = 2) ∧
      (forwardInner .H hTold = 1 ∧ forwardInner .T hTold = 1)
```

```lean
/-- **The forward slot bridge has Elga's three credences**: `θ` on Sunday, `θ / (2 - θ)` on
waking, `θ` after "Monday". -/
theorem forwardRule_values :
    forwardRule θ {.H} hSun = θ ∧ forwardRule θ {.H} hWake = θ / (2 - θ) ∧
      forwardRule θ {.H} hTold = θ
```

```lean
/-- **Elga's position is a stream theory**: the forward slot bridge satisfies common ground,
(5), (E1) and (E7). -/
theorem elga_forward (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, CommonGround (forwardRule θ) P) ∧ SundayPP θ (forwardRule θ) ∧ E1 θ (forwardRule θ) ∧
      E7 (forwardRule θ) ∧ ¬ L1 θ (forwardRule θ)
```

```lean
/-- What the forward slot bridge gives up: on Sunday its probability of waking is `1 - θ / 2`,
not `1`. -/
theorem wakingProb_forward :
    rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress univ hWake /
      rhoAll (lewisExp θ) (lewisExp θ).memory forwardAddress univ hSun = 1 - θ / 2
```

```lean
/-- **No bridge that is certain on Sunday of waking satisfies (E7)**, whether or not it may
halt elsewhere. Elga's credences and Sunday-certainty of waking exclude each other for weights
on streams. -/
theorem not_e7_of_certainFor {b : Bridge Coin Stage}
    (hc : CertainFor (lewisExp θ) (lewisExp θ).memory b hSun .wake) :
    ¬ E7 (credAll (lewisExp θ) (lewisExp θ).memory b)
```


## `SOA/Problems/Forgetful.lean`

```lean
/-- The stages of forgetful Sleeping Beauty. -/
inductive Stage
  /-- Sunday, briefed. -/
  | sun
  /-- The Monday awakening. -/
  | mon
  /-- The Tuesday awakening (tails only). -/
  | tue
  /-- Wednesday, after the experiment. -/
  | wed
  deriving DecidableEq
```

```lean
/-- What a stage can observe. She is never told the day or the coin. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening during the experiment. -/
  | wake
  /-- Waking on Wednesday. -/
  | wednesday
  deriving DecidableEq
```

```lean
theorem Obs.sum_eq {M : Type*} [AddCommMonoid M] (f : Obs → M) :
    ∑ a, f a = f .sunday + f .wake + f .wednesday
```

```lean
/-- The last awakening before Wednesday: Monday on heads, Tuesday on tails. -/
def lastAwakening : Coin → Stage
  | .H => .mon
  | .T => .tue
```

```lean
/-- Physical continuity: one body, `sun → mon → (tue →) wed`. -/
def bodyLineage (c : Coin) : Lineage Stage where
  parent
    | .sun => none
    | .mon => some .sun
    | .tue => some .mon
    | .wed => some (lastAwakening c)
  rank
    | .sun => 0
    | .mon => 1
    | .tue => 2
    | .wed => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> cases c <;> simp [lastAwakening]
```

```lean
/-- Psychological continuity: Tuesday's Beauty starts from Sunday's memories, Monday's having
been erased. Wednesday's Beauty remembers her last awakening. -/
def memLineage (c : Coin) : Lineage Stage where
  parent
    | .sun => none
    | .mon => some .sun
    | .tue => some .sun
    | .wed => some (lastAwakening c)
  rank
    | .sun => 0
    | .mon => 1
    | .tue => 2
    | .wed => 3
  rank_lt := by
    rintro (_ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> cases c <;> simp [lastAwakening]
```

```lean
/-- The stages of each world. -/
def stages : Coin → Finset Stage
  | .H => {.sun, .mon, .wed}
  | .T => univ
```

```lean
/-- What each stage observes. -/
def obs : Stage → Obs
  | .sun => .sunday
  | .mon => .wake
  | .tue => .wake
  | .wed => .wednesday
```

```lean
/-- Forgetful Sleeping Beauty (Armstrong §2.3). -/
def forgetful : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body := bodyLineage
  memory := memLineage
  obs _ := obs
```

```lean
/-- Duplication with elimination: on tails Sunday's Beauty is duplicated into the copies `mon`
and `tue`; the copy `mon` is eliminated after waking and the copy `tue` lives to Wednesday.
Nobody forgets: the body lineage is the memory lineage. -/
def dupElim : Experiment Coin Stage Obs where
  prior _ := 1 / 2
  stages := stages
  body := memLineage
  memory := memLineage
  obs _ := obs
```

```lean
/-- Sunday's history. -/
abbrev hSun : List Obs := [.sunday]
```

```lean
/-- The history at an awakening. -/
abbrev hWake : List Obs := [.sunday, .wake]
```

```lean
/-- The history on Wednesday. -/
abbrev hWed : List Obs := [.sunday, .wake, .wednesday]
```

```lean
/-- The weight of the heads thread. -/
abbrev hW (b : Bridge Coin Stage) : ℚ := b.sel .H .wed
```

```lean
/-- The weight of the tails thread that reaches Wednesday. -/
abbrev tW (b : Bridge Coin Stage) : ℚ := b.sel .T .wed
```

```lean
/-- The weight of the tails thread of Monday's awakening (a thread of the memory lineage only). -/
abbrev tM (b : Bridge Coin Stage) : ℚ := b.sel .T .mon
```

```lean
theorem prior_eq (c : Coin) : forgetful.prior c = 1 / 2 := rfl
```

```lean
/-- Erasure is a disagreement between the lineages, and Tuesday is the only one. -/
theorem parent_ne_iff (c : Coin) (s : Stage) :
    (bodyLineage c).parent s ≠ (memLineage c).parent s ↔ s = .tue
```

```lean
/-- What Tuesday's Beauty remembers and what her body has lived through. -/
theorem recall_tue : forgetful.recall .T .tue = hWake ∧
    forgetful.lived .T .tue = [.sunday, .wake, .wake] := ⟨rfl, rfl⟩
```

```lean
/-- The body does not die on tails: its one thread runs through both awakenings. -/
theorem lived_wed_tails : forgetful.lived .T .wed = [.sunday, .wake, .wake, .wednesday] := rfl
```

```lean
theorem threads_memory_heads : threads forgetful forgetful.memory .H = {.wed}
```

```lean
theorem threads_memory_tails : threads forgetful forgetful.memory .T = {.mon, .wed}
```

```lean
theorem stream_memory_wed (c : Coin) : stream forgetful forgetful.memory c .wed = hWed
```

```lean
theorem stream_memory_mon : stream forgetful forgetful.memory .T .mon = hWake := rfl
```

```lean
theorem posOn_memory_iff (b : Bridge Coin Stage) :
    b.PosOn forgetful forgetful.memory ↔ 0 < hW b ∧ 0 < tW b ∧ 0 < tM b
```

```lean
theorem rho_sun (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hSun = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b univ hSun = 1 / 2 * (hW b + tW b + tM b)
```

```lean
theorem rho_wake (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hWake = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b univ hWake = 1 / 2 * (hW b + tW b + tM b)
```

```lean
theorem rho_wed (b : Bridge Coin Stage) :
    rho forgetful forgetful.memory b {.H} hWed = 1 / 2 * hW b ∧
      rho forgetful forgetful.memory b {.T} hWed = 1 / 2 * tW b ∧
      rho forgetful forgetful.memory b univ hWed = 1 / 2 * (hW b + tW b)
```

```lean
/-- **The `(T, Mon)` stream ends at the awakening**: nobody inherits Monday's memories. -/
theorem ended_wake (b : Bridge Coin Stage) :
    ended forgetful forgetful.memory b {.T} hWake = 1 / 2 * tM b ∧
      ended forgetful forgetful.memory b {.H} hWake = 0
```

```lean
/-- Sunday's credence in heads. -/
theorem cred_sun (b : Bridge Coin Stage) :
    cred forgetful forgetful.memory b {.H} hSun = hW b / (hW b + tW b + tM b)
```

```lean
/-- **The awakening credence is Sunday's**, for every bridge on threads (sure to wake) and every
event: waking is then certain. A forward bridge with weight on `sun` breaks this
(`credAll_forwardAddress`). -/
theorem cred_wake_eq_cred_sun (b : Bridge Coin Stage) (E : Finset Coin) :
    cred forgetful forgetful.memory b E hWake = cred forgetful forgetful.memory b E hSun
```

```lean
/-- Wednesday's credence in heads. -/
theorem cred_wed (b : Bridge Coin Stage) :
    cred forgetful forgetful.memory b {.H} hWed = hW b / (hW b + tW b)
```

```lean
/-- The bridge gives the untossed fair coin its chance on Sunday. -/
def Calibrated (b : Bridge Coin Stage) : Prop :=
  cred forgetful forgetful.memory b {.H} hSun = 1 / 2
```

```lean
theorem calibrated_iff {b : Bridge Coin Stage} (hb : b.PosOn forgetful forgetful.memory) :
    Calibrated b ↔ hW b = tW b + tM b
```

```lean
/-- **In the experiment a calibrated bridge is a halfer.** -/
theorem cred_wake_of_calibrated {b : Bridge Coin Stage} (hc : Calibrated b) :
    cred forgetful forgetful.memory b {.H} hWake = 1 / 2
```

```lean
/-- **Armstrong's three streams**: seen from an awakening, `1/2` on `(H, Mon)` (the heads
stream), `1/4` on `(T, Mon)` (the stream that ends here), `1/4` on `(T, Tue)` (the tails stream
that goes on to Wednesday). -/
theorem awakening_cells_of_calibrated {b : Bridge Coin Stage}
    (hb : b.PosOn forgetful forgetful.memory) (hc : Calibrated b) (hi : tW b = tM b) :
    rho forgetful forgetful.memory b {.H} hWed / rho forgetful forgetful.memory b univ hWake
        = 1 / 2 ∧
      ended forgetful forgetful.memory b {.T} hWake / rho forgetful forgetful.memory b univ hWake
        = 1 / 4 ∧
      rho forgetful forgetful.memory b {.T} hWed / rho forgetful forgetful.memory b univ hWake
        = 1 / 4
```

```lean
/-- **On Wednesday a calibrated sure-to-wake bridge gives heads more than `1/2`**: the stream
that ended took tails weight with it. The forward slot bridge is calibrated and gives `1/2`
(`credAll_forwardAddress`). -/
theorem half_lt_cred_wed_of_calibrated {b : Bridge Coin Stage}
    (hb : b.PosOn forgetful forgetful.memory) (hc : Calibrated b) :
    1 / 2 < cred forgetful forgetful.memory b {.H} hWed
```

```lean
/-- **The post's two-thirder**: with equal weight on the two tails streams, Wednesday is `2/3`. -/
theorem cred_wed_of_calibrated {b : Bridge Coin Stage} (hb : b.PosOn forgetful forgetful.memory)
    (hc : Calibrated b) (hi : tW b = tM b) :
    cred forgetful forgetful.memory b {.H} hWed = 2 / 3
```

```lean
/-- The census bridge of the memory lineage meets the hypotheses above. -/
theorem census_memory_calibrated :
    (census forgetful forgetful.memory).PosOn forgetful forgetful.memory ∧
      Calibrated (census forgetful forgetful.memory) ∧
      tW (census forgetful forgetful.memory) = tM (census forgetful forgetful.memory)
```

```lean
theorem threads_body (c : Coin) : threads forgetful forgetful.body c = {.wed}
```

```lean
theorem occurrences_body_sun (c : Coin) : occurrences forgetful forgetful.body c .wed hSun = 1
```

```lean
theorem occurrences_body_wake :
    occurrences forgetful forgetful.body .H .wed hWake = 1 ∧
      occurrences forgetful forgetful.body .T .wed hWake = 2
```

```lean
theorem occurrences_body_wed (c : Coin) : occurrences forgetful forgetful.body c .wed hWed = 1
```

```lean
theorem rhoC_body_sun (κ : Centring) (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body κ b {.H} hSun = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body κ b univ hSun = 1 / 2 * (hW b + tW b)
```

```lean
theorem rhoC_body_wed (κ : Centring) (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body κ b {.H} hWed = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body κ b univ hWed = 1 / 2 * (hW b + tW b)
```

```lean
theorem rhoC_body_wake_exist (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body .exist b {.H} hWake = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body .exist b univ hWake = 1 / 2 * (hW b + tW b)
```

```lean
theorem rhoC_body_wake_count (b : Bridge Coin Stage) :
    rhoC forgetful forgetful.body .count b {.H} hWake = 1 / 2 * hW b ∧
      rhoC forgetful forgetful.body .count b univ hWake = 1 / 2 * (hW b + 2 * tW b)
```

```lean
/-- Sunday's and Wednesday's credence under either body rule. -/
theorem credC_body_sun_wed (κ : Centring) (b : Bridge Coin Stage) :
    credC forgetful forgetful.body κ b {.H} hSun = hW b / (hW b + tW b) ∧
      credC forgetful forgetful.body κ b {.H} hWed = hW b / (hW b + tW b)
```

```lean
/-- The existential rule at an awakening. -/
theorem credC_body_exist (b : Bridge Coin Stage) :
    credC forgetful forgetful.body .exist b {.H} hWake = hW b / (hW b + tW b)
```

```lean
/-- The counting rule at an awakening: the tails body is counted twice. -/
theorem credC_body_count (b : Bridge Coin Stage) :
    credC forgetful forgetful.body .count b {.H} hWake = hW b / (hW b + 2 * tW b)
```

```lean
/-- A body rule gives the untossed fair coin its chance on Sunday. -/
def CalibratedBody (κ : Centring) (b : Bridge Coin Stage) : Prop :=
  credC forgetful forgetful.body κ b {.H} hSun = 1 / 2
```

```lean
theorem calibratedBody_iff (κ : Centring) {b : Bridge Coin Stage} (h1 : 0 < hW b)
    (h2 : 0 < tW b) : CalibratedBody κ b ↔ hW b = tW b
```

```lean
/-- **The existential body rule, calibrated on Sunday, is `1/2` at every time**, Wednesday
included: no stream has ended. -/
theorem credC_body_exist_of_calibrated {b : Bridge Coin Stage}
    (hc : CalibratedBody .exist b) :
    credC forgetful forgetful.body .exist b {.H} hWake = 1 / 2 ∧
      credC forgetful forgetful.body .exist b {.H} hWed = 1 / 2
```

```lean
/-- **The counting body rule, calibrated on Sunday, is the thirder**: `1/3` at an awakening,
back to `1/2` on Wednesday. -/
theorem credC_body_count_of_calibrated {b : Bridge Coin Stage} (h1 : 0 < hW b) (h2 : 0 < tW b)
    (hc : CalibratedBody .count b) :
    credC forgetful forgetful.body .count b {.H} hWake = 1 / 3 ∧
      credC forgetful forgetful.body .count b {.H} hWed = 1 / 2
```

```lean
/-- **The counting rule is not a semimeasure on remembered histories**: the awakening weighs
more than the Sunday it extends. -/
theorem not_isSemimeasure_rhoC_count {b : Bridge Coin Stage} (h2 : 0 < tW b) :
    ¬ IsSemimeasure (rhoC forgetful forgetful.body .count b univ)
```

```lean
/-- A rule for credences treats forgetting as death if it cannot tell forgetful Beauty from
the duplicate whose other copy is eliminated. -/
def ForgettingIsDeath
    (rule : Experiment Coin Stage Obs → Bridge Coin Stage → Finset Coin → List Obs → ℚ) : Prop :=
  ∀ b E h, rule forgetful b E h = rule dupElim b E h
```

```lean
/-- The memory-lineage credences of `dupElim` are those of forgetful Beauty: the two
experiments have the same stages, observations and memory lineage. -/
theorem cred_dupElim (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    cred dupElim dupElim.memory b E h = cred forgetful forgetful.memory b E h := rfl
```

```lean
/-- **Following memories, forgetting is death.** A definitional characterisation: Tuesday's
memory-parent is Sunday, which is the body-parent of a duplicate. Everything in "Choice M" is
therefore also a theorem about `dupElim`. -/
theorem forgettingIsDeath_memory : ForgettingIsDeath fun X => cred X X.memory
```

```lean
/-- In `dupElim` nobody forgets, so locating evidence on the body is no extra choice. -/
theorem credC_dupElim (κ : Centring) (b : Bridge Coin Stage) (E : Finset Coin) {h : List Obs}
    (hh : h ≠ []) : credC dupElim dupElim.body κ b E h = cred dupElim dupElim.memory b E h
```

```lean
/-- Following bodies, forgetting is not death, under either centring rule. The witness is on Sunday:
for every bridge with positive weight on the `(T, Mon)` thread the two experiments' Sunday
credences differ (the address bridge, for instance, gives heads `1/2` for forgetful Beauty and
`1/3` for the duplicate). On Wednesday, for one and the same bridge, they agree; see
`wednesday_body_ne_death` for the separately calibrated comparison. -/
theorem not_forgettingIsDeath_body (κ : Centring) :
    ¬ ForgettingIsDeath fun X => credC X X.body κ
```

```lean
/-- **The observable difference.** Calibrate both on Sunday. On Wednesday forgetful Beauty,
following her body, is at `1/2`; the survivor of the duplication is above `1/2`. -/
theorem wednesday_body_ne_death (κ : Centring) {b b' : Bridge Coin Stage}
    (hc : CalibratedBody κ b) (hb' : b'.PosOn dupElim dupElim.memory)
    (hc' : cred dupElim dupElim.memory b' {.H} hSun = 1 / 2) :
    credC forgetful forgetful.body κ b {.H} hWed = 1 / 2 ∧
      1 / 2 < credC dupElim dupElim.body κ b' {.H} hWed
```

```lean
/-- **The forward slot bridge** on the memory lineage: follow Sunday's Beauty to the Monday
slot or to the Tuesday slot; on heads the Tuesday slot is empty and that stream ends after
Sunday. -/
def forwardAddress : Bridge Coin Stage :=
  ⟨fun c s => match c, s with
    | .H, .sun => 1
    | .H, .wed => 1
    | .T, .mon => 1
    | .T, .wed => 1
    | _, _ => 0⟩
```

```lean
/-- **The forward slot bridge**: `1/2` on Sunday, `1/3` at an awakening, `1/2` on Wednesday.
A Sunday-calibrated stream theory that is a thirder; it is not sure to wake. -/
theorem credAll_forwardAddress :
    credAll forgetful forgetful.memory forwardAddress {.H} hSun = 1 / 2 ∧
      credAll forgetful forgetful.memory forwardAddress {.H} hWake = 1 / 3 ∧
      credAll forgetful forgetful.memory forwardAddress {.H} hWed = 1 / 2
```

```lean
/-- The address bridge (weight one on each body) is calibrated on Sunday under either body
rule. -/
theorem address_calibratedBody (κ : Centring) : CalibratedBody κ address
```


## `SOA/Problems/StreamMixture.lean`

```lean
/-- The observer-stream of thread `i.2` in world `i.1`, as a hypothesis about a stream. -/
noncomputable def threadHypothesis (i : W × S) (h : List α) : ℝ≥0∞ :=
  if h <+: stream X L i.1 i.2 then 1 else 0
```

```lean
/-- Every observer-stream is a semimeasure on finite streams. -/
theorem isSemimeasure_threadHypothesis (i : W × S) :
    SOA.Stream.IsSemimeasure (threadHypothesis X L i) where
  nil_le
```

```lean
/-- The prior weight of an observer-stream under a bridge. -/
noncomputable def threadWeight (b : Bridge W S) (i : W × S) : ℝ≥0∞ :=
  if i.2 ∈ threads X L i.1 then ENNReal.ofReal (X.prior i.1 * b.sel i.1 i.2 : ℚ) else 0
```

```lean
/-- **A problem is a stream mixture of its observer-streams.** -/
theorem ofReal_rho_eq_mixture [Fintype W] [Fintype S] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W S} (hb : b.Nonneg) (h : List α) :
    ENNReal.ofReal (rho X L b univ h : ℚ) =
      SOA.Stream.mixture (threadWeight X L b) (threadHypothesis X L) h
```

```lean
/-- A rational semimeasure is a semimeasure in the sense of `SOA.Stream`. -/
theorem IsSemimeasure.toStream [Fintype α] {ν : List α → ℚ} (hν : IsSemimeasure ν) :
    SOA.Stream.IsSemimeasure fun h => ENNReal.ofReal (ν h : ℚ) where
  nil_le := ENNReal.ofReal_le_one.2 (by exact_mod_cast hν.nil_le_one)
  superadditive h s
```


## `SOA/Problems/Temporal.lean`

```lean
/-- A lineage on stages: `parent s` is the stage that `s` continues, if any. `rank` is any
height function that witnesses well-foundedness (for instance the time of the stage). -/
structure Lineage (S : Type*) where
  /-- The stage this stage continues. -/
  parent : S → Option S
  /-- A height function: parents have smaller rank. -/
  rank : S → ℕ
  /-- Parents have smaller rank. -/
  rank_lt : ∀ s p, parent s = some p → rank p < rank s
```

```lean
/-- Ancestors of `s`, oldest first, following `f` for at most `n` steps. -/
def chainAux (f : S → Option S) : ℕ → S → List S
  | 0, s => [s]
  | n + 1, s =>
    match f s with
    | none => [s]
    | some p => chainAux f n p ++ [s]
```

```lean
/-- The chain of a stage: its ancestors, oldest first, ending in the stage itself. -/
def chain (L : Lineage S) (s : S) : List S := chainAux L.parent (L.rank s) s
```

```lean
theorem parent_eq_none_of_rank_eq_zero (L : Lineage S) {s : S} (h : L.rank s = 0) :
    L.parent s = none
```

```lean
theorem chainAux_eq (L : Lineage S) : ∀ (n m : ℕ) (s : S), L.rank s ≤ n → L.rank s ≤ m →
    chainAux L.parent n s = chainAux L.parent m s
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, s, hn, _ => by
    simp only [chainAux, L.parent_eq_none_of_rank_eq_zero (Nat.le_zero.1 hn)]
  | n + 1, 0, s, _, hm => by
    simp only [chainAux, L.parent_eq_none_of_rank_eq_zero (Nat.le_zero.1 hm)]
  | n + 1, m + 1, s, hn, hm => by
    cases hp : L.parent s with
    | none => simp only [chainAux, hp]
    | some p =>
      have := L.rank_lt s p hp
      simp only [chainAux, hp]
      rw [chainAux_eq L n m p (by omega) (by omega)]
```

```lean
theorem chain_of_parent_eq_none (L : Lineage S) {s : S} (h : L.parent s = none) :
    L.chain s = [s]
```

```lean
/-- The chain of a stage is the chain of its parent followed by the stage. -/
theorem chain_of_parent_eq_some (L : Lineage S) {s p : S} (h : L.parent s = some p) :
    L.chain s = L.chain p ++ [s]
```

```lean
/-- The leaves of a lineage among the stages `X`: the stages nobody in `X` continues. -/
def leaves [DecidableEq S] (L : Lineage S) (X : Finset S) : Finset S :=
  X.filter fun s => ∀ s' ∈ X, L.parent s' ≠ some s
```

```lean
/-- A temporal experiment: worlds with a prior, the stages (person-moments) each world
contains, two lineages on them, and what each stage observes. -/
structure Experiment (W S α : Type*) where
  /-- The prior of the world model on worlds. -/
  prior : W → ℚ
  /-- The stages that exist in a world. -/
  stages : W → Finset S
  /-- Physical continuity: the stage whose body this stage continues. -/
  body : W → Lineage S
  /-- Psychological continuity: the stage whose memories this stage starts from. -/
  memory : W → Lineage S
  /-- The new observation a stage makes. -/
  obs : W → S → α
```

```lean
/-- A bridge: a weight for every thread (leaf stage) of every world. -/
structure Bridge (W S : Type*) where
  /-- `sel w t`: program weight for "in world `w`, output the stream of thread `t`". -/
  sel : W → S → ℚ
```

```lean
/-- The threads of lineage `L` in world `w`: its leaves. -/
def threads [DecidableEq S] (w : W) : Finset S := (L w).leaves (X.stages w)
```

```lean
/-- The stream of a stage along lineage `L`: the observations of its chain, oldest first. -/
def stream (w : W) (s : S) : List α := ((L w).chain s).map (X.obs w)
```

```lean
/-- What a stage remembers: its stream along the memory lineage. -/
def Experiment.recall (w : W) (s : S) : List α := stream X X.memory w s
```

```lean
/-- What the body of a stage has gone through: its stream along the body lineage. -/
def Experiment.lived (w : W) (s : S) : List α := stream X X.body w s
```

```lean
theorem stream_of_parent_eq_none {w : W} {s : S} (h : (L w).parent s = none) :
    stream X L w s = [X.obs w s]
```

```lean
theorem stream_of_parent_eq_some {w : W} {s p : S} (h : (L w).parent s = some p) :
    stream X L w s = stream X L w p ++ [X.obs w s]
```

```lean
/-- The one-point semimeasure of an observer-stream: `1` on its prefixes. -/
def threadMass (w : W) (t : S) (h : List α) : ℚ := if h <+: stream X L w t then 1 else 0
```

```lean
/-- A list is a prefix of `s` iff it is `s` or one more symbol keeps it a prefix; the two cases
exclude each other and the symbol is unique. -/
theorem sum_ite_append_singleton_prefix [Fintype α] (h s : List α) (c : ℚ) :
    (∑ a, if h ++ [a] <+: s then c else 0) + (if s = h then c else 0) =
      if h <+: s then c else 0
```

```lean
/-- A semimeasure on finite streams, with rational values. -/
structure IsSemimeasure [Fintype α] (ν : List α → ℚ) : Prop where
  /-- Values are nonnegative. -/
  nonneg : ∀ h, 0 ≤ ν h
  /-- The empty history has weight at most one. -/
  nil_le_one : ν [] ≤ 1
  /-- The one-symbol extensions of a history weigh at most what it does. -/
  sum_append_singleton_le : ∀ h, ∑ a, ν (h ++ [a]) ≤ ν h
```

```lean
/-- Every observer-stream is a semimeasure on finite streams. -/
theorem isSemimeasure_threadMass [Fintype α] (w : W) (t : S) :
    IsSemimeasure (threadMass X L w t) where
  nonneg h
```

```lean
/-- The census bridge of a lineage: each world's weight is split evenly over its threads (SSA
with the threads as reference class). -/
def census : Bridge W S := ⟨fun w _ => 1 / (threads X L w).card⟩
```

```lean
/-- The address bridge: weight one for every thread (a fixed address per thread; SIA). -/
def address : Bridge W S := ⟨fun _ _ => 1⟩
```

```lean
/-- **Census over a description.** A description `φ w t` is what a program can read off the
observer on thread `t` in world `w` (a location, a physical make-up, a property of the stream).
The bridge finds the threads described by `d` and picks one of them uniformly; it is SSA with
reference class "the observers described by `d`". -/
def descriptionCensus {F : Type*} [DecidableEq F] (φ : W → S → F) (d : F) : Bridge W S :=
  ⟨fun w t => if φ w t = d then 1 / ((threads X L w).filter fun t' => φ w t' = d).card else 0⟩
```

```lean
/-- The census bridge is the census over the trivial description. -/
theorem descriptionCensus_unit :
    descriptionCensus X L (fun _ _ => ()) () = census X L
```

```lean
/-- The mixture `x • b + y • b'` of two bridges. -/
def Bridge.mix (x y : ℚ) (b b' : Bridge W S) : Bridge W S :=
  ⟨fun w t => x * b.sel w t + y * b'.sel w t⟩
```

```lean
/-- A bridge with nonnegative weights. -/
def Bridge.Nonneg (b : Bridge W S) : Prop := ∀ w t, 0 ≤ b.sel w t
```

```lean
/-- A bridge that gives positive weight to every `L`-thread of the experiment. -/
def Bridge.PosOn (b : Bridge W S) : Prop := ∀ w, ∀ t ∈ threads X L w, 0 < b.sel w t
```

```lean
theorem census_nonneg : (census X L).Nonneg := fun _ _ => by
  simp only [census, one_div, inv_nonneg, Nat.cast_nonneg]
```

```lean
/-- `ρ(E, h)`: the weight of the `L`-streams beginning with `h`, in the worlds of `E`. -/
def rho (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, if h <+: stream X L w t then b.sel w t else 0
```

```lean
/-- The weight of the `L`-streams that are exactly `h` (they end there), in the worlds of `E`. -/
def ended (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, if stream X L w t = h then b.sel w t else 0
```

```lean
/-- The credence in the world event `E` given the history `h`. -/
def cred [Fintype W] (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  rho X L b E h / rho X L b univ h
```

```lean
/-- `rho` is the mixture of the observer-streams' one-point semimeasures. -/
theorem rho_eq_sum_threadMass (b : Bridge W S) (E : Finset W) (h : List α) :
    rho X L b E h =
      ∑ w ∈ E, ∑ t ∈ threads X L w, X.prior w * b.sel w t * threadMass X L w t h
```

```lean
/-- **Where the mass goes.** The one-symbol extensions of `h` carry the weight of `h` minus the
weight of the streams that end at `h`. An identity, for every bridge. -/
theorem sum_rho_append_singleton_add_ended [Fintype α] (b : Bridge W S) (E : Finset W)
    (h : List α) :
    ∑ a, rho X L b E (h ++ [a]) + ended X L b E h = rho X L b E h
```

```lean
theorem rho_nonneg (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S} (hb : b.Nonneg) (E : Finset W)
    (h : List α) : 0 ≤ rho X L b E h
```

```lean
theorem ended_nonneg (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S} (hb : b.Nonneg) (E : Finset W)
    (h : List α) : 0 ≤ ended X L b E h
```

```lean
/-- **The stream weight of a problem is a semimeasure**, for a nonnegative bridge whose total
weight is at most one. -/
theorem isSemimeasure_rho [Fintype α] (hp : ∀ w, 0 ≤ X.prior w) {b : Bridge W S}
    (hb : b.Nonneg) (E : Finset W) (h1 : rho X L b E [] ≤ 1) :
    IsSemimeasure (rho X L b E) where
  nonneg := rho_nonneg X L hp hb E
  nil_le_one := h1
  sum_append_singleton_le h
```

```lean
/-- The observation `a` is **certain** after `h`: every thread through `h` makes it next. -/
def Certain (h : List α) (a : α) : Prop :=
  ∀ w, ∀ t ∈ threads X L w, h <+: stream X L w t → h ++ [a] <+: stream X L w t
```

```lean
/-- An observation that every thread through `h` makes next carries all the weight of `h`. -/
theorem rho_append_singleton_of_certain (b : Bridge W S) (E : Finset W) {h : List α} {a : α}
    (hc : ∀ w ∈ E, ∀ t ∈ threads X L w, h <+: stream X L w t → h ++ [a] <+: stream X L w t) :
    rho X L b E (h ++ [a]) = rho X L b E h
```

```lean
/-- **Certain observations move no credence.** If every thread through `h` observes `a` next,
the credence in every world event is the same before and after. -/
theorem cred_append_singleton_of_certain [Fintype W] (b : Bridge W S) (E : Finset W)
    {h : List α} {a : α} (hc : Certain X L h a) :
    cred X L b E (h ++ [a]) = cred X L b E h
```

```lean
/-- The weight of the streams beginning with `h` when the bridge may stop at any stage:
`b.sel w s` is the weight of "output the stream of stage `s`, then end". -/
def rhoAll (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ s ∈ X.stages w, if h <+: stream X L w s then b.sel w s else 0
```

```lean
/-- The credence in `E` given `h` of a bridge that may stop at any stage. -/
def credAll [Fintype W] (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  rhoAll X L b E h / rhoAll X L b univ h
```

```lean
/-- The bridge never stops before the end of a life: no weight off the threads. -/
def Bridge.LeafOnly (b : Bridge W S) : Prop :=
  ∀ w, ∀ s ∈ X.stages w, s ∉ threads X L w → b.sel w s = 0
```

```lean
/-- The observation `a` is certain after `h` **for the bridge `b`**: none of its weight ends at
`h` and none goes to another symbol. -/
def CertainFor (b : Bridge W S) (h : List α) (a : α) : Prop :=
  ∀ w, ∀ s ∈ X.stages w, b.sel w s ≠ 0 → h <+: stream X L w s → h ++ [a] <+: stream X L w s
```

```lean
/-- For a leaf-only bridge `rhoAll` is `rho`. -/
theorem rhoAll_eq_rho {b : Bridge W S} (hb : b.LeafOnly X L) (E : Finset W) (h : List α) :
    rhoAll X L b E h = rho X L b E h
```

```lean
theorem credAll_eq_cred [Fintype W] {b : Bridge W S} (hb : b.LeafOnly X L) (E : Finset W)
    (h : List α) : credAll X L b E h = cred X L b E h
```

```lean
/-- What is certain in the experiment is certain for every leaf-only bridge. -/
theorem certainFor_of_leafOnly {b : Bridge W S} (hb : b.LeafOnly X L) {h : List α} {a : α}
    (hc : Certain X L h a) : CertainFor X L b h a
```

```lean
theorem rhoAll_append_singleton_of_certainFor {b : Bridge W S} (E : Finset W) {h : List α}
    {a : α} (hc : CertainFor X L b h a) : rhoAll X L b E (h ++ [a]) = rhoAll X L b E h
```

```lean
/-- **An observation that is certain for the bridge moves none of its credences.** This is the
general form of `cred_append_singleton_of_certain`; the hypothesis is about the bridge, and a
bridge that may halt before the observation does not satisfy it. -/
theorem credAll_append_singleton_of_certainFor [Fintype W] {b : Bridge W S} (E : Finset W)
    {h : List α} {a : α} (hc : CertainFor X L b h a) :
    credAll X L b E (h ++ [a]) = credAll X L b E h
```

```lean
/-- The number of stages on the `L`-chain of `t` that remember exactly `h`. -/
def occurrences (w : W) (t : S) (h : List α) : ℕ :=
  ((L w).chain t).countP fun s => X.recall w s = h
```

```lean
/-- How a thread is weighed by the evidence "I remember `h`". -/
inductive Centring
  /-- Weigh the thread fully if some stage of it remembers `h`. -/
  | exist
  /-- Weigh the thread once for every stage of it that remembers `h`. -/
  | count
  deriving DecidableEq
```

```lean
/-- The factor a centring rule gives a thread with `n` stages remembering the evidence. -/
def Centring.weight : Centring → ℕ → ℚ
  | .exist, n => if 0 < n then 1 else 0
  | .count, n => n
```

```lean
/-- The weight of "I remember `h`" in the worlds of `E`: threads of `L`, located by the
centring rule `κ`. -/
def rhoC [DecidableEq S] (κ : Centring) (b : Bridge W S) (E : Finset W) (h : List α) : ℚ :=
  ∑ w ∈ E, X.prior w * ∑ t ∈ threads X L w, b.sel w t * κ.weight (occurrences X L w t h)
```

```lean
/-- The credence in `E` of a stage that remembers `h`, under the centring rule `κ`. -/
def credC [DecidableEq S] [Fintype W] (κ : Centring) (b : Bridge W S) (E : Finset W)
    (h : List α) : ℚ :=
  rhoC X L κ b E h / rhoC X L κ b univ h
```

```lean
/-- **In the memory lineage a recall occurs at most once on a thread**, and it does exactly
when it is a nonempty prefix of the thread's stream. -/
theorem occurrences_memory (w : W) (t : S) (h : List α) :
    occurrences X X.memory w t h = if h ≠ [] ∧ h <+: stream X X.memory w t then 1 else 0
```

```lean
/-- **In the memory lineage every centring rule is the stream weight.** Locating evidence on a
thread is a choice only for lineages along which memories do not accumulate. -/
theorem rhoC_memory [DecidableEq S] (κ : Centring) (b : Bridge W S) (E : Finset W)
    {h : List α} (hh : h ≠ []) :
    rhoC X X.memory κ b E h = rho X X.memory b E h
```

```lean
/-- The number of stages of world `w` that remember exactly `h`. -/
def stageCount [DecidableEq S] (w : W) (h : List α) : ℕ :=
  ((X.stages w).filter fun s => X.recall w s = h).card
```

```lean
/-- SIA applied to stages (Armstrong's reading of SIA in the SOA post, §1.1): the renormalised
expected number of stages that remember `h`. It is a function of the history but is not
obtained from weights on streams. -/
def sia [DecidableEq S] [Fintype W] (E : Finset W) (h : List α) : ℚ :=
  (∑ w ∈ E, X.prior w * stageCount X w h) / ∑ w, X.prior w * stageCount X w h
```


## `SOA/Sculpture.lean`

```lean
/-- A bridge rule: the program weight of the observer at `r`, given the set of observers in
the world. Positional code ignores the set; census code normalises over it. -/
structure Rule where
  /-- `weight s r`: weight of the observer at `r` when the observers present are `s`. -/
  weight : Finset Side → Side → ℚ
```

```lean
/-- The bridge a rule induces in a population (`pop w` = the places holding an observer). -/
def Rule.bridge (ρ : Rule) (pop : World → Finset Side) : Bridge :=
  ⟨fun w r => if r ∈ pop w then ρ.weight (pop w) r else 0⟩
```

```lean
/-- Place `B` holds a non-observer (a sterile girlfriend, a ship model, nothing). The
`A`-observer exists in exactly the same worlds as before. -/
def sculpted (w : World) : Finset Side := (occupants w).filter (· = .A)
```

```lean
/-- **Sculpture invariance**: the `A`-observer's answer does not depend on whether the other
place holds an observer. -/
def SculptureInvariant (ρ : Rule) : Prop :=
  labelPost (ρ.bridge occupants) = labelPost (ρ.bridge sculpted)
```

```lean
/-- Fixed-address (slot) code: weight `1/2` on each place, whoever else exists. -/
def slotRule : Rule := ⟨fun _ _ => 1 / 2⟩
```

```lean
/-- Census code: pick uniformly among the observers present. -/
def censusRule : Rule := ⟨fun s _ => 1 / s.card⟩
```

```lean
theorem Rule.nonneg_bridge {ρ : Rule} (hρ : ∀ s r, 0 ≤ ρ.weight s r) (pop : World → Finset Side) :
    (ρ.bridge pop).Nonneg := fun w r => by
  simp only [Rule.bridge]
  split_ifs
  · exact hρ _ _
  · exact le_rfl
```

```lean
theorem sculpted_A (c : Coin) (g : Side) (hocc : occupied ⟨c, g⟩ .A) :
    sculpted ⟨c, g⟩ = {.A}
```

```lean
/-- **With a sculpture every rule is a thirder.** The lone `A`-observer gets the same weight
`ρ {A} A` in all three worlds where she exists. -/
theorem labelPost_sculpted (ρ : Rule) (h : ρ.weight {.A} .A ≠ 0) :
    labelPost (ρ.bridge sculpted) = 1 / 3
```

```lean
/-- Under the principle, every rule that outputs a lone observer answers `1/3`. -/
theorem labelPost_eq_third_of_invariant {ρ : Rule} (hρ : SculptureInvariant ρ)
    (h : ρ.weight {.A} .A ≠ 0) : labelPost (ρ.bridge occupants) = 1 / 3
```

```lean
theorem labelPost_slotRule_occupants : labelPost (slotRule.bridge occupants) = 1 / 3
```

```lean
theorem slotRule_invariant : SculptureInvariant slotRule
```

```lean
/-- With Boston's child, census answers `1/2` (it is `SOA.census` on the relevant worlds). -/
theorem labelPost_censusRule_occupants : labelPost (censusRule.bridge occupants) = 1 / 2
```

```lean
theorem labelPost_censusRule_sculpted : labelPost (censusRule.bridge sculpted) = 1 / 3
```

```lean
theorem censusRule_not_invariant : ¬ SculptureInvariant censusRule
```

```lean
/-- **The principle, applied uniformly, makes every `A`-only history thirder**: in particular
Beauty after she sees the label `A`, under every nonnegative rule that outputs a lone observer. -/
theorem post_eq_third_of_invariant {ρ : Rule} (hρ0 : ∀ s r, 0 ≤ ρ.weight s r)
    (hρ : SculptureInvariant ρ) (h1 : ρ.weight {.A} .A ≠ 0) {K : Side → Hist → ℚ}
    (hK : ∀ r h, 0 ≤ K r h) {h : Hist} (hB : K .B h = 0) (hA : K .A h ≠ 0) :
    post (ρ.bridge occupants) K h = 1 / 3
```

```lean
/-- **The principle contradicts §1.6.1.** If a rule gives the halfer answer to some `A`-only
history (Beauty after the label), it violates sculpture invariance. -/
theorem not_invariant_of_halfer {ρ : Rule} (hρ0 : ∀ s r, 0 ≤ ρ.weight s r)
    (h1 : ρ.weight {.A} .A ≠ 0) {K : Side → Hist → ℚ} (hK : ∀ r h, 0 ≤ K r h) {h : Hist}
    (hB : K .B h = 0) (hA : K .A h ≠ 0) (hhalf : post (ρ.bridge occupants) K h = 1 / 2) :
    ¬ SculptureInvariant ρ := fun hρ => by
  rw [post_eq_third_of_invariant hρ0 hρ h1 hK hB hA] at hhalf
  norm_num at hhalf
```

```lean
/-- Beauty after the label, under census code, is the halfer of §1.6.1. -/
theorem post_censusRule_after_label {K : Side → Hist → ℚ} (hK : ∀ r h, 0 ≤ K r h) {h : Hist}
    (hB : K .B h = 0) (hA : K .A h ≠ 0) : post (censusRule.bridge occupants) K h = 1 / 2
```

```lean
/-- The other observer has a counterpart of your history `h`: under the map `f`, a history of
the same weight. This is §1.8 condition 4 ("a function `f` mapping `h_A` to `h_B`") without its
clause "of low Kolmogorov complexity in `L`". -/
def HasCounterpart (K : Side → Hist → ℚ) (f : Hist → Hist) (h : Hist) : Prop :=
  K .B (f h) = K .A h
```

```lean
/-- **The principle with the post-anthropic exception**, for an admissible class `F` of maps
(Stuart: those of low complexity in `L`): for every `A`-only history without an admissible
counterpart, the answer is the sculpted answer. -/
def InvariantExcept (ρ : Rule) (F : Set (Hist → Hist)) (K : Side → Hist → ℚ) : Prop :=
  ∀ h, K .B h = 0 → K .A h ≠ 0 → (¬ ∃ f ∈ F, HasCounterpart K f h) →
    post (ρ.bridge occupants) K h = labelPost (ρ.bridge sculpted)
```

```lean
/-- Under the restricted principle every history without an admissible counterpart is
thirder. -/
theorem post_eq_third_unless {ρ : Rule} {F : Set (Hist → Hist)} {K : Side → Hist → ℚ}
    (hρ : InvariantExcept ρ F K) (h1 : ρ.weight {.A} .A ≠ 0) {h : Hist} (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (hno : ¬ ∃ f ∈ F, HasCounterpart K f h) :
    post (ρ.bridge occupants) K h = 1 / 3
```

```lean
/-- **A halfer answer needs the exception**: under the restricted principle, an `A`-only
history answered `1/2` (Beauty after the label, §1.6.1) has an admissible counterpart. -/
theorem counterpart_of_halfer {ρ : Rule} {F : Set (Hist → Hist)} {K : Side → Hist → ℚ}
    (hρ : InvariantExcept ρ F K) (h1 : ρ.weight {.A} .A ≠ 0) {h : Hist} (hB : K .B h = 0)
    (hA : K .A h ≠ 0) (hhalf : post (ρ.bridge occupants) K h = 1 / 2) :
    ∃ f ∈ F, HasCounterpart K f h
```

```lean
/-- A kernel whose histories end in a place label: the observer at `r` has history `(x, r)`
with weight `π x`. Beauty after seeing her plaque (`x` = her shared history before it) and the
Sailor's children with lives of equal weight (`x` = a life, `r` = its city) are both of this
form. -/
def labelled {X : Type} (π : X → ℚ) : Side → X × Side → ℚ :=
  fun r p => if p.2 = r then π p.1 else 0
```

```lean
/-- Swap the label. -/
def swapLabel {X : Type} (p : X × Side) : X × Side := (p.1, p.2.swap)
```

```lean
/-- **Condition 4 without the complexity clause holds for both problems.** In every labelled
kernel, swapping the label is a counterpart of every `A`-history. -/
theorem labelled_hasCounterpart {X : Type} (π : X → ℚ) (x : X) :
    HasCounterpart (labelled π) swapLabel (x, .A)
```

```lean
/-- `SOA.divergentLives` (the Sailor's children of `SOA/FourWorld.lean`) is a labelled kernel. -/
theorem divergentLives_eq_labelled :
    divergentLives = labelled fun n : ℕ => 1 / ((n : ℚ) + 2)
```

```lean
/-- So with all maps admissible the exception covers the Sailor's Child too, and the restricted
principle says nothing about it: the thirder verdict for the Sailor needs the swap to be
inadmissible for him and admissible for Beauty, i.e. the complexity clause in `L`. -/
theorem sailor_hasCounterpart (n : ℕ) :
    ∃ f ∈ (Set.univ : Set (ℕ × Side → ℕ × Side)), HasCounterpart divergentLives f (n, .A)
```


## `SOA/Shadow.lean`

```lean
/-- Solomonoff's normalisation of a semimeasure `ν` on finite strings: at every step the
continuation probabilities are renormalised over the symbols that continue the stream, so the
mass that a semimeasure loses when its output stops is spread back over the continuations. -/
noncomputable def normalize (ν : List α → ℝ) : List α → ℝ
  | [] => 1
  | a :: h => ν [a] / (∑ b, ν [b]) * normalize (fun t => ν (a :: t)) h
```

```lean
theorem normalize_nil (ν : List α → ℝ) : normalize ν [] = 1 := rfl
```

```lean
theorem normalize_append_singleton (ν : List α → ℝ) (h : List α) (a : α) :
    normalize ν (h ++ [a]) = normalize ν h * (ν (h ++ [a]) / ∑ b, ν (h ++ [b]))
```

```lean
/-- The normalised semimeasure loses no mass. -/
theorem sum_normalize_append_singleton (ν : List α → ℝ) (h : List α)
    (hν : ∑ b, ν (h ++ [b]) ≠ 0) :
    ∑ a, normalize ν (h ++ [a]) = normalize ν h
```

```lean
/-- A catastrophe model. The world parameter `θ : Θ` has prior `prior`. In each epoch an observer
in world `θ` dies with probability `risk θ` (her stream ends); otherwise she survives and
observes `a : α` with probability `obs θ a`. The survival-only model of the anthropic-shadow
argument is the case where `obs θ` does not depend on `θ` (for instance `α = Unit`). -/
structure Model (Θ α : Type*) [Fintype Θ] [Fintype α] where
  /-- Prior weight of world `θ`. -/
  prior : Θ → ℝ
  /-- Prior weights are nonnegative. -/
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ θ, prior θ = 1
  /-- Probability of catastrophe (death of the observer) per epoch in world `θ`. -/
  risk : Θ → ℝ
  /-- Risks are nonnegative. -/
  risk_nonneg : ∀ θ, 0 ≤ risk θ
  /-- Risks are at most one. -/
  risk_le_one : ∀ θ, risk θ ≤ 1
  /-- Law of the observation made by a survivor in world `θ`. -/
  obs : Θ → α → ℝ
  /-- Observation probabilities are nonnegative. -/
  obs_nonneg : ∀ θ a, 0 ≤ obs θ a
  /-- Each observation law is a probability distribution. -/
  sum_obs : ∀ θ, ∑ a, obs θ a = 1
```

```lean
/-- Survival probability per epoch. -/
def surv (θ : Θ) : ℝ := 1 - m.risk θ
```

```lean
theorem surv_nonneg (θ : Θ) : 0 ≤ m.surv θ := sub_nonneg.2 (m.risk_le_one θ)
```

```lean
theorem surv_le_one (θ : Θ) : m.surv θ ≤ 1 := sub_le_self _ (m.risk_nonneg θ)
```

```lean
/-- Likelihood of the observations `h` in world `θ`, given survival. -/
def lik (θ : Θ) (h : List α) : ℝ := (h.map (m.obs θ)).prod
```

```lean
/-- World `θ`'s stream semimeasure: the probability that the observer survives `|h|` epochs and
observes `h`. -/
def stream (θ : Θ) (h : List α) : ℝ := m.surv θ ^ h.length * m.lik θ h
```

```lean
/-- SOA's semimeasure over the observer's stream: the prior mixture of the worlds' streams. -/
def mass (h : List α) : ℝ := ∑ θ, m.prior θ * m.stream θ h
```

```lean
/-- SOA's (unnormalised) posterior `P(θ | h) = π(θ) ν_θ(h) / M(h)`. -/
noncomputable def post (h : List α) (θ : Θ) : ℝ := m.prior θ * m.stream θ h / m.mass h
```

```lean
/-- SOA's predictive probability `M(h ++ h') / M(h)`. -/
noncomputable def cond (h h' : List α) : ℝ := m.mass (h ++ h') / m.mass h
```

```lean
/-- SOA's probability of surviving the next epoch after `h`. -/
noncomputable def survNext (h : List α) : ℝ := ∑ a, m.cond h [a]
```

```lean
/-- Per-world normalised mixture: normalise each world's stream, then mix by the prior. -/
noncomputable def normMass (h : List α) : ℝ := ∑ θ, m.prior θ * normalize (m.stream θ) h
```

```lean
/-- Posterior on `θ` under the per-world normalised mixture. -/
noncomputable def normPost (h : List α) (θ : Θ) : ℝ :=
  m.prior θ * normalize (m.stream θ) h / m.normMass h
```

```lean
/-- Predictive probability under the per-world normalised mixture. -/
noncomputable def normCond (h h' : List α) : ℝ := m.normMass (h ++ h') / m.normMass h
```

```lean
/-- Predictive probability under Solomonoff's normalisation of the mixture `M` itself. -/
noncomputable def globalCond (h h' : List α) : ℝ :=
  normalize m.mass (h ++ h') / normalize m.mass h
```

```lean
theorem prior_ne_zero_exists : ∃ θ, m.prior θ ≠ 0
```

```lean
theorem lik_nil (θ : Θ) : m.lik θ [] = 1 := rfl
```

```lean
theorem lik_append_singleton (θ : Θ) (h : List α) (a : α) :
    m.lik θ (h ++ [a]) = m.lik θ h * m.obs θ a
```

```lean
theorem lik_nonneg (θ : Θ) (h : List α) : 0 ≤ m.lik θ h
```

```lean
theorem stream_nonneg (θ : Θ) (h : List α) : 0 ≤ m.stream θ h
```

```lean
theorem stream_append_singleton (θ : Θ) (h : List α) (a : α) :
    m.stream θ (h ++ [a]) = m.stream θ h * (m.surv θ * m.obs θ a)
```

```lean
theorem sum_stream_append_singleton (θ : Θ) (h : List α) :
    ∑ a, m.stream θ (h ++ [a]) = m.surv θ * m.stream θ h
```

```lean
theorem mass_nonneg (h : List α) : 0 ≤ m.mass h
```

```lean
theorem post_nonneg (h : List α) (θ : Θ) : 0 ≤ m.post h θ
```

```lean
theorem sum_post (h : List α) (hm : m.mass h ≠ 0) : ∑ θ, m.post h θ = 1
```

```lean
/-- **The death mass.** One epoch after `h`, SOA's semimeasure has lost exactly the mass of the
streams that end in that epoch: `Σ_θ π(θ) · risk θ · ν_θ(h)`. -/
theorem sum_mass_append_singleton (h : List α) :
    ∑ a, m.mass (h ++ [a]) = m.mass h - ∑ θ, m.prior θ * m.risk θ * m.stream θ h
```

```lean
/-- SOA's probability of surviving the next epoch is the posterior expectation of the survival
probability. -/
theorem survNext_eq (h : List α) : m.survNext h = ∑ θ, m.post h θ * m.surv θ
```

```lean
/-- **No quantum immortality under SOA.** If every world the prior allows carries a positive
catastrophe risk, then after any history the probability of surviving the next epoch is `< 1`. -/
theorem survNext_lt_one (hrisk : ∀ θ, m.prior θ ≠ 0 → 0 < m.risk θ) (h : List α) :
    m.survNext h < 1
```

```lean
/-- Normalising world `θ`'s stream removes the survival factor and leaves the observation
likelihood (for a world that is not certain death). -/
theorem normalize_stream (θ : Θ) (hs : m.risk θ < 1) (h : List α) :
    normalize (m.stream θ) h = m.lik θ h
```

```lean
theorem normMass_eq (hs : ∀ θ, m.risk θ < 1) (h : List α) :
    m.normMass h = ∑ θ, m.prior θ * m.lik θ h
```

```lean
theorem normPost_eq (hs : ∀ θ, m.risk θ < 1) (h : List α) (θ : Θ) :
    m.normPost h θ = m.prior θ * m.lik θ h / ∑ θ', m.prior θ' * m.lik θ' h
```

```lean
/-- **Immortality under per-world normalisation**: the probability of surviving the next epoch
(of making *some* next observation) is `1`. -/
theorem sum_normCond (hs : ∀ θ, m.risk θ < 1) (h : List α) (hm : m.normMass h ≠ 0) :
    ∑ a, m.normCond h [a] = 1
```

```lean
/-- Under per-world normalisation the prediction is the ordinary Bayesian one, made with the
survival-blind posterior `normPost`. -/
theorem normCond_eq_sum (hs : ∀ θ, m.risk θ < 1) (h : List α) (a : α) :
    m.normCond h [a] = ∑ θ, m.normPost h θ * m.obs θ a
```

```lean
/-- **The exact anthropic shadow under per-world normalisation.** In the survival-only model
(observations carry no information about `θ`), the normalised posterior is the prior after every
history of survivals. -/
theorem normPost_eq_prior (hs : ∀ θ, m.risk θ < 1) {q : α → ℝ} (hq : ∀ θ, m.obs θ = q)
    (h : List α) (hh : (h.map q).prod ≠ 0) (θ : Θ) :
    m.normPost h θ = m.prior θ
```

```lean
/-- **SOA's posterior is the survival-blind (normalised) posterior reweighted by the survival
likelihood `surv θ ^ |h|`.** The two posteriors differ exactly by the mass that the
normalisation spreads back over continuing streams. -/
theorem post_eq_reweight (hs : ∀ θ, m.risk θ < 1) (h : List α) (θ : Θ) :
    m.post h θ = m.normPost h θ * m.surv θ ^ h.length /
      ∑ θ', m.normPost h θ' * m.surv θ' ^ h.length
```

```lean
theorem mass_append_singleton_le (h : List α) (a : α) : m.mass (h ++ [a]) ≤ m.mass h
```

```lean
theorem normalize_mass_ne_zero (h : List α) (hm : m.mass h ≠ 0) : normalize m.mass h ≠ 0
```

```lean
/-- SOA's one-step prediction mixes the worlds by posterior times survival probability. -/
theorem cond_eq_sum (h : List α) (a : α) :
    m.cond h [a] = ∑ θ, m.post h θ * m.surv θ * m.obs θ a
```

```lean
/-- **Solomonoff's normalisation of the mixture is SOA conditioned on surviving the next
epoch.** -/
theorem globalCond_eq (h : List α) (hm : m.mass h ≠ 0) (a : α) :
    m.globalCond h [a] = m.cond h [a] / m.survNext h
```

```lean
/-- So the globally normalised prediction mixes the worlds with SOA's posterior *updated on
survival of the next epoch*: survival stays evidence about `θ`. -/
theorem globalCond_eq_sum (h : List α) (hm : m.mass h ≠ 0) (a : α) :
    m.globalCond h [a] = ∑ θ, m.post h θ * m.surv θ / m.survNext h * m.obs θ a
```

```lean
/-- **Immortality under Solomonoff's normalisation.** -/
theorem sum_globalCond (h : List α) (hm : m.mass h ≠ 0) (hs : m.survNext h ≠ 0) :
    ∑ a, m.globalCond h [a] = 1
```

```lean
/-- Posterior on `θ` after `n` survivals in the survival-only model. -/
noncomputable def survPost (n : ℕ) (θ : Θ) : ℝ :=
  m.prior θ * m.surv θ ^ n / ∑ θ', m.prior θ' * m.surv θ' ^ n
```

```lean
/-- Probability of surviving the next epoch after `n` survivals in the survival-only model. -/
noncomputable def survExp (n : ℕ) : ℝ := ∑ θ, m.survPost n θ * m.surv θ
```

```lean
theorem post_eq_survPost {q : α → ℝ} (hq : ∀ θ, m.obs θ = q) (h : List α)
    (hh : (h.map q).prod ≠ 0) (θ : Θ) :
    m.post h θ = m.survPost h.length θ
```

```lean
theorem survNext_eq_survExp {q : α → ℝ} (hq : ∀ θ, m.obs θ = q) (h : List α)
    (hh : (h.map q).prod ≠ 0) :
    m.survNext h = m.survExp h.length
```

```lean
theorem survPost_nonneg (n : ℕ) (θ : Θ) : 0 ≤ m.survPost n θ
```

```lean
theorem sum_survPost_pos {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1) (n : ℕ) :
    0 < ∑ θ, m.prior θ * m.surv θ ^ n
```

```lean
theorem sum_survPost {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1) (n : ℕ) :
    ∑ θ, m.survPost n θ = 1
```

```lean
/-- **Survival is evidence against risk.** A world with prior weight and lower risk than `θ`
drives the posterior on `θ` to zero. -/
theorem tendsto_survPost_zero {θ θ' : Θ} (hp : m.prior θ' ≠ 0) (hlt : m.risk θ' < m.risk θ) :
    Tendsto (m.survPost · θ) atTop (𝓝 0)
```

```lean
/-- **The posterior on the safest world rises with every survival.** -/
theorem monotone_survPost {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1)
    (hmin : ∀ θ, m.risk θ₀ ≤ m.risk θ) :
    Monotone (m.survPost · θ₀)
```

```lean
/-- **SOA's survival forecast tends to the best survival probability the prior allows.** If
`θ₀` has prior weight and the lowest risk among the worlds with prior weight, the probability of
surviving the next epoch tends to `surv θ₀`; it stays below `1` unless that world is risk-free. -/
theorem tendsto_survExp {θ₀ : Θ} (hp : m.prior θ₀ ≠ 0) (hs : m.risk θ₀ < 1)
    (hmin : ∀ θ, m.prior θ ≠ 0 → m.risk θ₀ ≤ m.risk θ) :
    Tendsto m.survExp atTop (𝓝 (m.surv θ₀))
```

```lean
/-- **When SOA has an exact shadow.** Survival leaves SOA's posterior at the prior for every
number of survivals iff all worlds with prior weight share one positive survival probability:
survival is uninformative. -/
theorem survPost_eq_prior_iff :
    (∀ n, m.survPost n = m.prior) ↔ ∃ c, 0 < c ∧ ∀ θ, m.prior θ ≠ 0 → m.surv θ = c
```

```lean
/-- **When SOA has quantum immortality.** SOA predicts certain survival after every number of
survivals iff every world with prior weight is risk-free, i.e. iff the semimeasure loses no
mass. -/
theorem survExp_eq_one_iff :
    (∀ n, m.survExp n = 1) ↔ ∀ θ, m.prior θ ≠ 0 → m.risk θ = 0
```

```lean
/-- Immortality implies the shadow, in SOA. -/
theorem survPost_eq_prior_of_survExp_eq_one (H : ∀ n, m.survExp n = 1) (n : ℕ) :
    m.survPost n = m.prior
```

```lean
/-- Two worlds with prior `1/2` each, risk `1/2` (`true`) and `1/4` (`false`), and no
observations beyond survival. -/
noncomputable def twoRisks : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 / 2 else 1 / 4
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp
```

```lean
theorem twoRisks_risk_pos : ∀ θ, twoRisks.prior θ ≠ 0 → 0 < twoRisks.risk θ
```

```lean
/-- **Negative test for the shadow under SOA.** After one survival SOA's posterior on the riskier
world is `2/5`, not the prior `1/2`, while the per-world normalised posterior stays `1/2`. -/
theorem twoRisks_post_ne_normPost :
    twoRisks.post [()] true = 2 / 5 ∧ twoRisks.normPost [()] true = 1 / 2
```

```lean
/-- Constant risk `1/2`: shadow without immortality. -/
noncomputable def constRisk : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun _ => 1 / 2
  risk_nonneg := fun _ => by norm_num
  risk_le_one := fun _ => by norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp
```

```lean
/-- **Shadow does not imply immortality.** With equal risks SOA's posterior never moves, yet
SOA's survival forecast is `1/2`. So "shadow ⟺ immortality" fails inside SOA. -/
theorem constRisk_shadow_not_immortal :
    (∀ n, constRisk.survPost n = constRisk.prior) ∧ ¬ ∀ n, constRisk.survExp n = 1
```

```lean
/-- Two worlds whose survivors see a signal: the risky world (`true`, risk `1/2`) shows `true`
with probability `1/4`, the safe world (`false`, risk `0`) with probability `3/4`. -/
noncomputable def signal : Model Bool Bool where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 / 2 else 0
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun θ a => if θ then (if a then 1 / 4 else 3 / 4) else (if a then 3 / 4 else 1 / 4)
  obs_nonneg := fun θ a => by cases θ <;> cases a <;> norm_num
  sum_obs := fun θ => by cases θ <;> norm_num
```

```lean
/-- **Solomonoff's normalisation gives immortality but no shadow.** Before any observation,
SOA predicts the signal `true` with probability `7/16` (and death with `1/4`); Solomonoff's
normalised mixture predicts it with `7/12`, i.e. SOA conditioned on survival; the per-world
normalised mixture predicts `1/2`, the prior average. Both normalisations sum to `1` over the
next symbol, but only the per-world one ignores survival. -/
theorem signal_three_predictions :
    signal.cond [] [true] = 7 / 16 ∧ signal.survNext [] = 3 / 4 ∧
      signal.globalCond [] [true] = 7 / 12 ∧ signal.normCond [] [true] = 1 / 2
```

```lean
/-- The history "I survived the catastrophe" as a world-dependent life kernel: in world `w` the
survivors `S w` have it, everyone else's stream has ended. -/
noncomputable def survived (S : W → Finset O) : W → O → Unit → ℝ≥0∞ :=
  fun w o _ => if o ∈ S w then 1 else 0
```

```lean
/-- The prior `μ` reweighted by `f`: `P(E) = ∫_E f dμ / ∫ f dμ`. -/
noncomputable def reweight (μ : Measure W) (f : W → ℝ≥0∞) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, f w ∂μ) / ∫⁻ w, f w ∂μ
```

```lean
/-- After surviving, the posterior under any bridge is the prior reweighted by the bridge's
weight on the streams that continue: `Σ_{o ∈ S w} sel w o`, the population analogue of the
survival probability `surv θ`. -/
theorem postDep_survived (μ : Measure W) (b : Bridge W O) (S : W → Finset O) (E : Set W) :
    postDep μ b (survived S) () E = reweight μ (fun w => ∑ o ∈ S w, b.sel w o) E
```

```lean
/-- **Census over the survivors: the exact shadow.** The census bridge whose reference class is
the observers alive after the catastrophe gives total weight `1` to the continuing streams of
every world with a survivor, which is per-world normalisation. If the catastrophe never kills
everyone, the posterior after surviving is the prior. -/
theorem postDep_censusBridge_survivors (μ : Measure W) (S : W → Finset O)
    (hne : ∀ w, (S w).Nonempty) (E : Set W) :
    postDep μ (censusBridge S) (survived S) () E = μ E / μ Set.univ
```

```lean
/-- **Census over the pre-catastrophe population: survival is evidence.** The posterior is the
prior reweighted by the surviving fraction `|S w| / |P w|`. -/
theorem postDep_censusBridge_population (μ : Measure W) (P S : W → Finset O)
    (hSP : ∀ w, S w ⊆ P w) (E : Set W) :
    postDep μ (censusBridge P) (survived S) () E =
      reweight μ (fun w => ((S w).card : ℝ≥0∞) / (P w).card) E
```

```lean
/-- **Fixed-address bridge: survival is evidence, weighted by the number of survivors (SIA).** -/
theorem postDep_addressBridge (μ : Measure W) (P S : W → Finset O) (hSP : ∀ w, S w ⊆ P w)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (E : Set W) :
    postDep μ (addressBridge (fun w o => o ∈ P w) c) (survived S) () E =
      reweight μ (fun w => ((S w).card : ℝ≥0∞)) E
```

```lean
/-- Survivors: observer `0` only in world `true`, both in world `false`. -/
def halfKilled : Bool → Finset (Fin 2) := fun w => if w then {0} else Finset.univ
```

```lean
theorem halfKilled_nonempty (w : Bool) : (halfKilled w).Nonempty
```

```lean
/-- Census over survivors: `P(true | survived) = 1/2`, the prior. Census over the population and
the address bridge: `P(true | survived) = 1/3`. -/
theorem halfKilled_posteriors :
    postDep Measure.count (censusBridge halfKilled) (survived halfKilled) () {true} = 2⁻¹ ∧
      postDep Measure.count (censusBridge fun _ => Finset.univ) (survived halfKilled) ()
        {true} = 3⁻¹ ∧
      postDep Measure.count (addressBridge (fun _ (o : Fin 2) => o ∈ Finset.univ) 1)
        (survived halfKilled) () {true} = 3⁻¹
```


## `SOA/Simulation.lean`

```lean
lemma (§IV)
```

```lean
lemma -/
```

```lean
/-- Bostrom's `(*)`: the fraction of observers with human-type experiences who are simulated. -/
noncomputable def fsim (fP fI NI : ℝ) : ℝ :=
  fP * fI * NI / (fP * fI * NI + 1)
```

```lean
/-- `(*)` from the counts: `f_P N H` simulated observers per `f_P N H + H` observers, with
`N = f_I N_I` and `H > 0` observers per history (simulated or not). -/
theorem fsim_of_counts (fP fI NI H : ℝ) (hH : 0 < H) (hx : 0 ≤ fP * fI * NI) :
    fP * (fI * NI) * H / (fP * (fI * NI) * H + H) = fsim fP fI NI
```

```lean
/-- **Bostrom's trilemma.** For all `δ, ε > 0` there is an `M` such that if posthuman
civilisations run at least `M` simulations each, then `f_P ≤ δ` (1), `f_I ≤ δ` (2), or
`f_sim ≥ 1 - ε` (3). -/
theorem trilemma {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ fP fI NI : ℝ, M ≤ NI → fP ≤ δ ∨ fI ≤ δ ∨ 1 - ε ≤ fsim fP fI NI
```

```lean
/-- The bridge weight on the simulated observers of world `w`. -/
noncomputable def simWeight (b : General.Bridge W O) (sim : W → O → Prop)
    [∀ w o, Decidable (sim w o)]
    (w : W) : ℝ≥0∞ :=
  ∑ o, if sim w o then b.sel w o else 0
```

```lean
/-- The bridge weight on all observers of world `w`. -/
noncomputable def totalWeight (b : General.Bridge W O) (w : W) : ℝ≥0∞ :=
  ∑ o, b.sel w o
```

```lean
/-- The credence of being simulated, given that the world lies in `E`: the bridge weight of
simulated observers over the weight of all observers, for a history all of them share. -/
noncomputable def simPost (μ : Measure W) (b : General.Bridge W O) (sim : W → O → Prop)
    [∀ w o, Decidable (sim w o)] (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, simWeight b sim w ∂μ) / ∫⁻ w in E, totalWeight b w ∂μ
```

```lean
/-- A bridge whose simulated weight is the fraction `x` of its total weight in every world of
`E` gives credence `x`. -/
theorem simPost_eq_of_proportional (μ : Measure W) (b : General.Bridge W O) {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (hprop : ∀ w ∈ E, simWeight b sim w = x * totalWeight b w)
    (h0 : ∫⁻ w in E, totalWeight b w ∂μ ≠ 0) (ht : ∫⁻ w in E, totalWeight b w ∂μ ≠ ⊤) :
    simPost μ b sim E = x
```

```lean
/-- Bostrom's `f_sim` in world `w`: the fraction of the observers-like-you who are simulated. -/
noncomputable def simFrac (R : W → Finset O) (w : W) : ℝ≥0∞ :=
  ((R w).filter (sim w)).card / (R w).card
```

```lean
theorem sum_ite_mem_filter (R : W → Finset O) (w : W) (c : ℝ≥0∞) :
    (∑ o, if sim w o then (if o ∈ R w then c else 0) else 0) = ((R w).filter (sim w)).card * c
```

```lean
theorem simWeight_censusBridge (R : W → Finset O) (w : W) :
    simWeight (General.censusBridge R) sim w = simFrac sim R w
```

```lean
/-- **The census over all observers-like-you is the bland indifference principle.**
Conditional on worlds with `f_sim = x`, the credence of being simulated is `x`. -/
theorem simPost_censusBridge (μ : Measure W) (R : W → Finset O) {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤) (hne : ∀ w ∈ E, (R w).Nonempty)
    (hfrac : ∀ w ∈ E, simFrac sim R w = x) (h0 : μ E ≠ 0) (ht : μ E ≠ ⊤) :
    simPost μ (General.censusBridge R) sim E = x
```

```lean
/-- **The fixed-address bridge (SIA) satisfies the bland indifference principle too.**
Conditional on `f_sim = x` in every world of `E` (with a bounded number of observers-like-you,
so that the total weight is finite), the credence is `x`. -/
theorem simPost_addressBridge (μ : Measure W) (R : W → Finset O) {c : ℝ≥0∞} {E : Set W}
    (hE : MeasurableSet E) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (hne : ∀ w ∈ E, (R w).Nonempty) (hfrac : ∀ w ∈ E, simFrac sim R w = x)
    (h0 : ∫⁻ w in E, totalWeight (General.addressBridge (fun w o => o ∈ R w) c) w ∂μ ≠ 0)
    (ht : ∫⁻ w in E, totalWeight (General.addressBridge (fun w o => o ∈ R w) c) w ∂μ ≠ ⊤) :
    simPost μ (General.addressBridge (fun w o => o ∈ R w) c) sim E = x
```

```lean
/-- A bridge with weight `α w` for each unsimulated and `β w` for each simulated
observer-like-you. -/
def kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) : General.Bridge W O :=
  ⟨fun w o => if o ∈ R w then (if sim w o then β w else α w) else 0⟩
```

```lean
/-- The number of simulated observers-like-you in `w`. -/
def nSim (R : W → Finset O) (w : W) : ℕ := ((R w).filter (sim w)).card
```

```lean
/-- The number of unsimulated observers-like-you in `w`. -/
def nReal (R : W → Finset O) (w : W) : ℕ := ((R w).filter fun o => ¬ sim w o).card
```

```lean
theorem simWeight_kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) (w : W) :
    simWeight (kindBridge sim R α β) sim w = nSim sim R w * β w
```

```lean
theorem totalWeight_kindBridge (R : W → Finset O) (α β : W → ℝ≥0∞) (w : W) :
    totalWeight (kindBridge sim R α β) w = nSim sim R w * β w + nReal sim R w * α w
```

```lean
/-- In a single world with `r` unsimulated and `s` simulated observers-like-you, the credence
of being simulated is `β s / (β s + α r)`. -/
theorem simPost_kindBridge_singleton (μ : Measure W) (R : W → Finset O) (α β : W → ℝ≥0∞)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) :
    simPost μ (kindBridge sim R α β) sim {w} =
      nSim sim R w * β w / (nSim sim R w * β w + nReal sim R w * α w)
```

```lean
/-- The credence `β s / (β s + α r)` as a real number. -/
noncomputable def credence (s r : ℕ) (α β : ℝ) : ℝ :=
  s * β / (s * β + r * α)
```

```lean
theorem simPost_kindBridge_toReal (μ : Measure W) (R : W → Finset O) (α β : W → ℝ≥0∞)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) (hα : α w ≠ ⊤) (hβ : β w ≠ ⊤) :
    (simPost μ (kindBridge sim R α β) sim {w}).toReal =
      credence (nSim sim R w) (nReal sim R w) (α w).toReal (β w).toReal
```

```lean
/-- `f_sim` in a world with `r` unsimulated and `s` simulated observers-like-you. -/
noncomputable def frac (s r : ℕ) : ℝ := s / (s + r)
```

```lean
/-- **Within the two-price family, the bland indifference principle is `α = β`.** In a world
with both simulated and unsimulated observers-like-you, and positive finite prices `α`, `β` (one
per kind), the credence equals `f_sim` iff the bridge prices both kinds equally. Bridges that
price individual observers differently can satisfy `(#)` with unequal prices
(`simPost_unequal_prices`); the general condition is `simPost_eq_of_proportional`. -/
theorem bland_iff {s r : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    credence s r α β = frac s r ↔ α = β
```

```lean
/-- The description-length bridge: a simulated observer costs `k` extra bits to locate. -/
noncomputable def dlBridge (R : W → Finset O) (α : W → ℝ≥0∞) (k : ℕ) : General.Bridge W O :=
  kindBridge sim R α fun w => 2⁻¹ ^ k * α w
```

```lean
/-- **Description-length credence**: `s / (s + 2^k r)`. -/
theorem credence_dlBridge (s r k : ℕ) {α : ℝ} (hα : 0 < α) (hsr : s + r ≠ 0) :
    credence s r α ((2 : ℝ)⁻¹ ^ k * α) = s / (s + 2 ^ k * r)
```

```lean
theorem simPost_dlBridge_toReal (μ : Measure W) (R : W → Finset O) (α : W → ℝ≥0∞) (k : ℕ)
    (w : W) (h0 : μ {w} ≠ 0) (ht : μ {w} ≠ ⊤) (hα0 : α w ≠ 0) (hα : α w ≠ ⊤)
    (hne : (R w).Nonempty) :
    (simPost μ (dlBridge sim R α k) sim {w}).toReal =
      nSim sim R w / (nSim sim R w + 2 ^ k * nReal sim R w)
```

```lean
/-- If `s ≤ 2^k r`, the description-length credence of being simulated is at most `1/2`. This
only restates the hypothesis; for fixed `k` and growing `s` the credence still tends to `1`
(`credence_dlBridge_ninetyNine`). -/
theorem credence_dlBridge_le_half {s r k : ℕ} (h : s ≤ 2 ^ k * r) :
    (s : ℝ) / (s + 2 ^ k * r) ≤ 1 / 2
```

```lean
/-- **Paying for the index, asymmetrically.** With `s = 2^k` simulations, each costing exactly
the `k` bits that name it, and the `r` unsimulated observers charged nothing, the credence of
being simulated is `1/(1 + r)` however many simulations there are. Charging the unsimulated
observers their index too gives `1/2` (`credence_both_indexed`). -/
theorem credence_dlBridge_index (r k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) / ((2 ^ k : ℕ) + 2 ^ k * r) = 1 / (1 + r)
```

```lean
/-- **The indifference principle fails for the description-length bridge.** With both kinds
present and any positive location cost, the credence differs from `f_sim`. -/
theorem dl_ne_frac {s r k : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) :
    credence s r 1 ((2 : ℝ)⁻¹ ^ k * 1) ≠ frac s r
```

```lean
/-- At `s = 2^k r` the description-length credence is `1/2` while `f_sim = 2^k/(2^k + 1)`. This
is one point, not a bound: for fixed `k` the credence still tends to `1` as `s → ∞`
(`credence_dlBridge_ninetyNine`). -/
theorem dl_at_threshold (r k : ℕ) (hr : r ≠ 0) :
    ((2 ^ k * r : ℕ) : ℝ) / ((2 ^ k * r : ℕ) + 2 ^ k * r) = 1 / 2 ∧
      frac (2 ^ k * r) r = 2 ^ k / (2 ^ k + 1)
```

```lean
/-- **A fixed location cost does not stop Bostrom's limit**: with `s = 99 · 2^k r` simulated
observers the description-length credence is `99/100`, for every `k`. -/
theorem credence_dlBridge_ninetyNine (k r : ℕ) (hr : r ≠ 0) :
    credence (99 * 2 ^ k * r) r 1 ((2 : ℝ)⁻¹ ^ k * 1) = 99 / 100
```

```lean
/-- **Cheaper simulated observers**: if simulated observers are `k ≥ 1` bits cheaper to locate,
the credence of being simulated exceeds `f_sim`. -/
theorem frac_lt_credence_of_cheaper {s r k : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) :
    frac s r < credence s r 1 ((2 : ℝ) ^ k)
```

```lean
/-- **Symmetric indexing gives `1/2`**: if the `2^k` simulated observers pay `k` bits for their
index and the `2^j` unsimulated ones pay `j` bits for theirs, the credence is `1/2` whatever the
counts. -/
theorem credence_both_indexed (k j : ℕ) :
    credence (2 ^ k) (2 ^ j) ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ k) = 1 / 2
```

```lean
/-- **`(#)` does not force equal prices**: a bridge with weights `1, 3` on the two unsimulated
and `3, 1` on the two simulated observers gives credence `f_sim = 1/2`. -/
theorem simPost_unequal_prices :
    simPost (Measure.dirac ()) (⟨fun _ o => ![1, 3, 3, 1] o⟩ : General.Bridge Unit (Fin 4))
      (fun _ o => 2 ≤ o.val) Set.univ = 2⁻¹
```

```lean
/-- Observers `0, …, n` are all like you. -/
def everyone : Unit → Finset (Fin (n + 1)) := fun _ => univ
```

```lean
/-- Observer `0` is unsimulated, the other `n` are simulated. -/
def simulated : Unit → Fin (n + 1) → Prop := fun _ o => o ≠ 0
```

```lean
theorem card_simulated : ((univ : Finset (Fin (n + 1))).filter fun o => o ≠ 0).card = n
```

```lean
theorem nSim_example : nSim (simulated n) (everyone n) () = n := card_simulated n
```

```lean
theorem nReal_example : nReal (simulated n) (everyone n) () = 1
```

```lean
/-- The census credence is Bostrom's `f_sim = n/(n+1)`. -/
theorem census_example :
    simPost (Measure.dirac ()) (General.censusBridge (everyone n)) (simulated n) Set.univ =
      n / (n + 1)
```

```lean
/-- The description-length credence with `k` bits of location cost is `n/(n + 2^k)`. -/
theorem dl_example (k : ℕ) :
    (simPost (Measure.dirac ()) (dlBridge (simulated n) (everyone n) (fun _ => 1) k)
      (simulated n) {()}).toReal = n / (n + 2 ^ k)
```

```lean
/-- Two equiprobable worlds: in `false` one unsimulated observer, in `true` one unsimulated and
one simulated. -/
def twoR : Bool → Finset (Fin 2) := fun w => if w then univ else {0}
```

```lean
/-- Observer `1` in world `true` is the simulated one. -/
def twoSim : Bool → Fin 2 → Prop := fun w o => w = true ∧ o = 1
```

```lean
/-- **Census: `1/4`**, the average over the worlds of `f_sim` (`0` and `1/2`). -/
theorem twoWorlds_census :
    simPost Measure.count (General.censusBridge twoR) twoSim Set.univ = 4⁻¹
```

```lean
/-- **Address bridge: `1/3`**, the expected number of simulated observers over the expected
number of observers. -/
theorem twoWorlds_address :
    simPost Measure.count (General.addressBridge (fun w o => o ∈ twoR w) 1) twoSim Set.univ =
      3⁻¹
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


## `SOA/Solomonoff/BridgeMixture.lean`

```lean
/-- A bridge rule: program weight for "given world `w`, output observer `o`'s stream". -/
structure Bridge (W O : Type*) where
  /-- `sel w o`: program weight for "in world `w`, output observer `o`'s stream". -/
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


## `SOA/Solomonoff/Coding.lean`

```lean
theorem

For a lower semicomputable discrete semimeasure `μ : α → ℝ≥0∞` (`LowerSemicomputable μ`,
`∑' x, μ x ≤ 1`) there is a prefix machine on which every `x` has a program of length at most
`-log₂ μ x + 2`. The machine is built with the Kraft–Chaitin theorem
(`SOA.Solomonoff.KraftChaitin`): watch the rational lower approximations of `μ`, and the first
time the approximation of `μ x` exceeds `2^{-k}` request a program of length `k + 1` for `x`.
For each `x` the requests weigh less than `μ x` in total, so all of them are honoured.
```

```lean
theorem is usually credited to Levin (1974) and Chaitin (1975). These
attributions are from memory: the proof here is the standard Kraft–Chaitin argument and has not
been checked against the sources.
-/
```

```lean
theorem tsum_unpair (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n.unpair.1 n.unpair.2 = ∑' (a) (b), f a b
```

```lean
/-- The dyadic weights `2^{-(k+1)}` over those `k` with `2^{-k} < m` sum to at most `m`. -/
theorem tsum_ite_inv_two_pow_lt_le (m : ℝ≥0∞) :
    ∑' k : ℕ, (if (2⁻¹ : ℝ≥0∞) ^ k < m then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) ≤ m
```

```lean
theorem twoPowNeg_add_natCast (k : ℕ∞) (c : ℕ) :
    twoPowNeg (k + c) = twoPowNeg k * 2⁻¹ ^ c
```

```lean
/-- Precomposing a lower semicomputable function with a computable map. -/
theorem LowerSemicomputable.comp {β γ : Type} [Primcodable β] [Primcodable γ] {f : γ → ℝ≥0∞}
    (hf : LowerSemicomputable f) {g : β → γ} (hg : Computable g) :
    LowerSemicomputable fun b => f (g b)
```

```lean
/-- Stage `s` of the approximation `q` of `x` exceeds `2^{-k}`. -/
def exceeds (q : α → ℕ → ℕ × ℕ) (x : α) (k s : ℕ) : Bool :=
  decide ((q x s).2 < (q x s).1 * 2 ^ k)
```

```lean
/-- Stage `s` is the first at which the approximation `q` of `x` exceeds `2^{-k}` (for an
increasing approximation). -/
def issued (q : α → ℕ → ℕ × ℕ) (x : α) (k s : ℕ) : Bool :=
  exceeds q x k s && (s == 0 || !exceeds q x k (s - 1))
```

```lean
/-- The request stream of an approximation `q`: stage `⟨encode x, k, s⟩` requests a program of
length `k + 1` for `x` if `s` is the first stage at which `q x` exceeds `2^{-k}`. -/
def requests (q : α → ℕ → ℕ × ℕ) (n : ℕ) : Option (ℕ × α) :=
  (decode₂ α n.unpair.1).bind fun x =>
    bif issued q x n.unpair.2.unpair.1 n.unpair.2.unpair.2 then
      some (n.unpair.2.unpair.1 + 1, x)
    else none
```

```lean
theorem exceeds_iff {q : α → ℕ → ℕ × ℕ} {x : α} {k s : ℕ} :
    exceeds q x k s = true ↔ (2⁻¹ : ℝ≥0∞) ^ k < ((q x s).1 : ℝ≥0∞) / (q x s).2
```

```lean
theorem computable_requests {q : α → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable (requests q)
```

```lean
theorem requests_pair {q : α → ℕ → ℕ × ℕ} {x : α} {k s : ℕ} (h : issued q x k s = true) :
    requests q (Nat.pair (encode x) (Nat.pair k s)) = some (k + 1, x)
```

```lean
/-- The weight requested at stage `⟨a, k, s⟩`. -/
theorem reqWeight_lengths_requests (q : α → ℕ → ℕ × ℕ) (n : ℕ) :
    reqWeight (lengths (requests q) n) = (decode₂ α n.unpair.1).elim 0 fun x =>
      if issued q x n.unpair.2.unpair.1 n.unpair.2.unpair.2 = true then
        (2⁻¹ : ℝ≥0∞) ^ (n.unpair.2.unpair.1 + 1) else 0
```

```lean
theorem exceeds_mono {x : α} {k s s' : ℕ} (hss : s ≤ s') (h : exceeds q x k s = true) :
    exceeds q x k s' = true
```

```lean
/-- At most one stage issues the request `(k + 1, x)`. -/
theorem issued_unique {x : α} {k s s' : ℕ} (h : issued q x k s = true)
    (h' : issued q x k s' = true) : s = s'
```

```lean
theorem lt_of_exceeds {x : α} {k s : ℕ} (h : exceeds q x k s = true) : (2⁻¹ : ℝ≥0∞) ^ k < μ x
```

```lean
/-- If `2^{-k} < μ x`, some stage issues the request `(k + 1, x)`. -/
theorem exists_issued {x : α} {k : ℕ} (h : (2⁻¹ : ℝ≥0∞) ^ k < μ x) :
    ∃ s, issued q x k s = true
```

```lean
/-- The requests for one `x` weigh at most `μ x`, so a semimeasure requests weight at most
`1`. -/
theorem tsum_reqWeight_requests_le :
    ∑' n, reqWeight (lengths (requests q) n) ≤ ∑' x, μ x
```

```lean
/-- The prefix machine of a lower semicomputable `μ : α → ℝ≥0∞`: the Kraft–Chaitin machine of the
requests "a program of length `k + 1` for `x`", one for each `k` such that a rational lower
approximation of `μ x` is seen to exceed `2^{-k}`. -/
noncomputable def ofSemimeasure {μ : α → ℝ≥0∞} (hμ : LowerSemicomputable μ) : PrefixMachine α :=
  ofRequests (requests hμ.choose) (computable_requests hμ.choose_spec.1)
```

```lean
/-- **Coding theorem, program form.** On the machine of a lower semicomputable discrete
semimeasure `μ`, if `2^{-k} < μ x` then `x` has a program of length `k + 1`. -/
theorem KP_ofSemimeasure_le (hsum : ∑' x, μ x ≤ 1) {x : α} {k : ℕ}
    (h : (2⁻¹ : ℝ≥0∞) ^ k < μ x) : (ofSemimeasure hμ).KP x ≤ (k + 1 : ℕ)
```

```lean
/-- **Coding theorem, weight form.** `μ x ≤ 4 * 2^{-KP x}` on the machine of a lower
semicomputable discrete semimeasure `μ`. -/
theorem le_twoPowNeg_KP_ofSemimeasure (hsum : ∑' x, μ x ≤ 1) (x : α) :
    μ x ≤ 4 * twoPowNeg ((ofSemimeasure hμ).KP x)
```

```lean
theorem lowerSemicomputable_M_singleton (U : MonoMachine α) :
    LowerSemicomputable fun x : α => M U [x]
```

```lean
theorem tsum_M_singleton_le_one (U : MonoMachine α) : ∑' x, M U [x] ≤ 1
```

```lean
/-- **Prefix complexity is at most monotone letter complexity.** For every monotone machine `U`,
the prefix machine of `x ↦ M U [x]` has `KP x ≤ KU U x + 2`. -/
theorem KP_ofSemimeasure_M_le_KU (U : MonoMachine α) (x : α) :
    (ofSemimeasure (lowerSemicomputable_M_singleton U)).KP x ≤ KU U x + 2
```

```lean
/-- A prefix machine is *optimal* when its complexity is, up to an additive constant, at most
that of every prefix machine. -/
def Optimal (V : PrefixMachine α) : Prop :=
  ∀ W : PrefixMachine α, ∃ c : ℕ, ∀ x, V.KP x ≤ W.KP x + c
```

```lean
/-- **An optimal prefix machine exists**: the machine of the letter probabilities of a universal
monotone machine. -/
theorem optimal_ofSemimeasure_M {U : MonoMachine α} (hU : Universal U) :
    (ofSemimeasure (lowerSemicomputable_M_singleton U)).Optimal
```

```lean
theorem exists_optimal (α : Type) [Primcodable α] : ∃ V : PrefixMachine α, V.Optimal
```

```lean
/-- **Prefix complexity is at most monotone letter complexity**, for an optimal prefix machine
and every monotone machine, up to an additive constant. -/
theorem KP_le_KU (hV : V.Optimal) (U : MonoMachine α) : ∃ c : ℕ, ∀ x, V.KP x ≤ KU U x + c
```

```lean
/-- **Coding theorem.** An optimal prefix machine `V` assigns every lower semicomputable discrete
semimeasure `μ` short programs: `μ x ≤ 2 ^ c * 2^{-V.KP x}`. -/
theorem le_twoPowNeg_KP (hV : V.Optimal) (hμ : LowerSemicomputable μ) (hsum : ∑' x, μ x ≤ 1) :
    ∃ c : ℕ, ∀ x, μ x ≤ 2 ^ c * twoPowNeg (V.KP x)
```

```lean
/-- An optimal prefix machine has a program for every output. -/
theorem KP_lt_top (hV : V.Optimal) (x : α) : V.KP x < ⊤
```

```lean
/-- **Kraft's inequality** for prefix complexity. -/
theorem tsum_twoPowNeg_KP_le_one (V : PrefixMachine α) : ∑' x, twoPowNeg (V.KP x) ≤ 1
```

```lean
/-- **`KU` and prefix complexity agree up to an additive constant**, for a universal monotone
machine `U` and an optimal prefix machine `V`. -/
theorem Universal.KP_le_KU_and_KU_le_KP {U : MonoMachine α} (hU : Universal U)
    {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ x, V.KP x ≤ KU U x + c ∧ KU U x ≤ V.KP x + c
```

```lean
/-- **Coding theorem for letter probabilities.** For a universal monotone machine `U` and an
optimal prefix machine `V`, the probability that `U` starts its output with `x` is `2^{-V.KP x}`
up to a constant factor. -/
theorem Universal.twoPowNeg_KP_le_M_and_M_le {U : MonoMachine α} (hU : Universal U)
    {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ x, twoPowNeg (V.KP x + c) ≤ M U [x] ∧ M U [x] ≤ 2 ^ c * twoPowNeg (V.KP x)
```

```lean
theorem hold for the letter probabilities of the reference
universal machine, and an optimal prefix machine exists, so the two-sided bound is not vacuous. -/
```

```lean
theorem cannot be dropped: by Kraft's inequality
no prefix machine gives the constant function `1` on `ℕ` programs of bounded length. -/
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


## `SOA/Solomonoff/Complexity.lean`

```lean
/-- `q` describes `h` for `U`: on every tape beginning with `q`, the output of `U` eventually
begins with `h`. -/
def Describes (U : MonoMachine α) (q : List Bool) (h : List α) : Prop :=
  ∀ ω : Tape, ω.take q.length = q → ∃ n, h <+: U.run (ω.take n)
```

```lean
/-- Description complexity: the length of a shortest cylinder program for `h` (`⊤` if none). -/
noncomputable def Km (U : MonoMachine α) (h : List α) : ℕ∞ :=
  sInf ((fun q : List Bool => (q.length : ℕ∞)) '' {q | Describes U q h})
```

```lean
/-- Complexity of a single letter. -/
noncomputable def KU (U : MonoMachine α) (x : α) : ℕ∞ := Km U [x]
```

```lean
/-- `2^{-k}` for `k : ℕ∞`, with `2^{-⊤} = 0`. -/
noncomputable def twoPowNeg : ℕ∞ → ℝ≥0∞
  | ⊤ => 0
  | (n : ℕ) => 2⁻¹ ^ n
```

```lean
theorem twoPowNeg_top : twoPowNeg ⊤ = 0 := rfl
```

```lean
theorem twoPowNeg_coe (n : ℕ) : twoPowNeg n = 2⁻¹ ^ n := rfl
```

```lean
theorem Km_le_of_describes {U : MonoMachine α} {q : List Bool} {h : List α}
    (hq : Describes U q h) : Km U h ≤ q.length
```

```lean
/-- A shortest cylinder program exists whenever the complexity is finite. -/
theorem exists_describes_of_Km_ne_top {U : MonoMachine α} {h : List α} (hK : Km U h ≠ ⊤) :
    ∃ q, Describes U q h ∧ (q.length : ℕ∞) = Km U h
```

```lean
/-- If `q` describes `h` for `T` and `U` simulates `T` after `c`, then `c ++ q` describes `h`
for `U`. -/
theorem Simulates.describes {U T : MonoMachine α} {c q : List Bool} {h : List α}
    (hs : Simulates U T c) (hq : Describes T q h) : Describes U (c ++ q) h
```

```lean
/-- **Invariance.** Simulation after `c` costs at most `|c|` bits of complexity. -/
theorem Simulates.Km_le {U T : MonoMachine α} {c : List Bool} (hs : Simulates U T c)
    (h : List α) : Km U h ≤ Km T h + c.length
```

```lean
/-- **Invariance theorem.** A universal machine is optimal up to an additive constant. -/
theorem Universal.Km_le {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ c : ℕ, ∀ h, Km U h ≤ Km T h + c
```

```lean
theorem Universal.KU_le {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ c : ℕ, ∀ x, KU U x ≤ KU T x + c
```

```lean
/-- `2^{-Km U h} ≤ M U h`: the cylinder of a shortest program lies inside `Produces U h`. -/
theorem twoPowNeg_Km_le_M (U : MonoMachine α) (h : List α) : twoPowNeg (Km U h) ≤ M U h
```

```lean
/-- **Kraft's inequality** for single letters. -/
theorem tsum_twoPowNeg_KU_le_one (U : MonoMachine α) : ∑' x, twoPowNeg (KU U x) ≤ 1
```

```lean
/-- The machine that outputs `h` on every input. -/
def MonoMachine.const (h : List α) : MonoMachine α :=
  ⟨fun _ => h, fun _ _ _ => List.prefix_rfl, Computable.const _⟩
```

```lean
theorem Km_const (h : List α) : Km (MonoMachine.const h) h = 0
```

```lean
/-- A universal machine gives every finite output finite complexity. -/
theorem Universal.Km_lt_top {U : MonoMachine α} (hU : Universal U) (h : List α) :
    Km U h < ⊤
```

```lean
theorem Universal.KU_lt_top {U : MonoMachine α} (hU : Universal U) (x : α) : KU U x < ⊤
```

```lean
theorem twoPowNeg_antitone {m n : ℕ∞} (h : m ≤ n) : twoPowNeg n ≤ twoPowNeg m
```

```lean
/-- Over an infinite alphabet the complexity of letters is unbounded (by Kraft). -/
theorem exists_lt_KU [Infinite α] (U : MonoMachine α) (n : ℕ) : ∃ x, (n : ℕ∞) < KU U x
```

```lean
theorem computable_list_map {f : α → β} (hf : Computable f) : Computable (List.map f)
```

```lean
/-- Post-compose a machine with a computable map on letters. -/
def MonoMachine.map (f : α → β) (hf : Computable f) (U : MonoMachine α) : MonoMachine β where
  run p := (U.run p).map f
  mono p q h := (U.mono p q h).map f
  comp := (computable_list_map hf).comp U.comp
```

```lean
theorem MonoMachine.Km_map_le (U : MonoMachine α) (f : α → β) (hf : Computable f) (h : List α) :
    Km (U.map f hf) (h.map f) ≤ Km U h
```

```lean
/-- **Computable maps cost a constant.** For universal `U` (alphabet `α`) and `V` (alphabet
`β`) and computable `f`, `Km V (h.map f) ≤ Km U h + c_f`. -/
theorem Universal.Km_map_le {U : MonoMachine α} {V : MonoMachine β} (hV : Universal V)
    (f : α → β) (hf : Computable f) : ∃ c : ℕ, ∀ h, Km V (h.map f) ≤ Km U h + c
```

```lean
theorem Universal.KU_map_le {U : MonoMachine α} {V : MonoMachine β} (hV : Universal V)
    (f : α → β) (hf : Computable f) : ∃ c : ℕ, ∀ x, KU V (f x) ≤ KU U x + c
```

```lean
/-- A prefix machine: a partial computable map on bit strings whose domain is prefix-free. -/
structure PrefixMachine (α : Type) [Primcodable α] where
  /-- The partial map from programs to outputs. -/
  run : List Bool →. α
  /-- No program is a proper prefix of another. -/
  prefixFree : IsPrefixFree {q | (run q).Dom}
  /-- The map is partial computable. -/
  comp : Partrec run
```

```lean
/-- Prefix complexity for `V`: the length of a shortest program with output `x`. -/
noncomputable def KP (x : α) : ℕ∞ :=
  sInf ((fun q : List Bool => (q.length : ℕ∞)) '' {q | x ∈ V.run q})
```

```lean
theorem KP_le {q : List Bool} {x : α} (h : x ∈ V.run q) : V.KP x ≤ q.length
```

```lean
theorem exists_eq_KP {x : α} (hK : V.KP x ≠ ⊤) :
    ∃ q, x ∈ V.run q ∧ (q.length : ℕ∞) = V.KP x
```

```lean
theorem exists_code : ∃ c : Code, ∀ q, Code.eval c (encode q) = (V.run q).map encode
```

```lean
/-- A code computing `V.run` on encoded inputs. -/
noncomputable def code : Code := Classical.choose V.exists_code
```

```lean
theorem eval_code (q : List Bool) : Code.eval V.code (encode q) = (V.run q).map encode
```

```lean
/-- Run `V` for `|p|` steps on the prefix `p.take j`. -/
noncomputable def cand (p : List Bool) (j : ℕ) : Option α :=
  (Code.evaln p.length V.code (encode (p.take j))).bind decode
```

```lean
theorem mem_of_cand {p : List Bool} {j : ℕ} {y : α} (h : V.cand p j = some y) :
    y ∈ V.run (p.take j)
```

```lean
/-- At most one prefix of `p` is a program. -/
theorem cand_unique {p : List Bool} {j j' : ℕ} {y y' : α} (hj : j ≤ p.length)
    (hj' : j' ≤ p.length) (h : V.cand p j = some y) (h' : V.cand p j' = some y') : j = j'
```

```lean
theorem cand_mono {p p' : List Bool} {j : ℕ} {y : α} (hj : j ≤ p.length) (hpp : p <+: p')
    (h : V.cand p j = some y) : V.cand p' j = some y
```

```lean
/-- The last prefix length `≤ |p|` at which `V` halts within `|p|` steps. -/
noncomputable def idx (p : List Bool) : ℕ :=
  Nat.findGreatest (fun j => (V.cand p j).isSome) p.length
```

```lean
/-- The monotone machine of `V`: output `[V q]` once a program `q` has been read and has halted
within the number of bits read. -/
noncomputable def toMonoRun (p : List Bool) : List α := (V.cand p (V.idx p)).toList
```

```lean
theorem toMonoRun_of_cand {p : List Bool} {j : ℕ} {y : α} (hj : j ≤ p.length)
    (h : V.cand p j = some y) : V.toMonoRun p = [y]
```

```lean
theorem toMonoRun_mono (p p' : List Bool) (hpp : p <+: p') :
    V.toMonoRun p <+: V.toMonoRun p'
```

```lean
theorem cand_primrec : Primrec fun a : List Bool × ℕ => V.cand a.1 a.2
```

```lean
theorem toMonoRun_primrec : Primrec V.toMonoRun
```

```lean
/-- `V` as a monotone machine. -/
noncomputable def toMono : MonoMachine α where
  run := V.toMonoRun
  mono := V.toMonoRun_mono
  comp := V.toMonoRun_primrec.to_comp
```

```lean
/-- A program of `V` for `x` is a cylinder program for `x` on `V.toMono`. -/
theorem describes_toMono {q : List Bool} {x : α} (h : x ∈ V.run q) :
    Describes V.toMono q [x]
```

```lean
theorem KU_toMono_le (x : α) : KU V.toMono x ≤ V.KP x
```

```lean
/-- The prefix machine with the single program `[]`, which outputs `a`. -/
def pure (a : α) : PrefixMachine α where
  run q := ((if q = [] then some a else none : Option α) : Part α)
  prefixFree := by
    intro x hx y hy _
    simp only [Set.mem_ofPred_eq] at hx hy
    split_ifs at hx hy with h1 h2 <;> simp_all
  comp := Computable.ofOption (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
    (Primrec.const (some a)) (Primrec.const none)).to_comp
```

```lean
theorem KP_pure (a : α) : (pure a).KP a = 0
```

```lean
/-- **Invariance against prefix machines.** For universal `U` and any prefix machine `V`,
`KU U x ≤ KP V x + c_V`. -/
theorem Universal.KU_le_KP {U : MonoMachine α} (hU : Universal U) (V : PrefixMachine α) :
    ∃ c : ℕ, ∀ x, KU U x ≤ V.KP x + c
```


## `SOA/Solomonoff/ConditionalComplexity.lean`

```lean
/-- A conditional prefix machine: a partial computable map from a condition and a program to an
output, whose domain is prefix-free for each condition. -/
structure CondPrefixMachine (γ β : Type) [Primcodable γ] [Primcodable β] where
  /-- The partial map from a condition and a program to an output. -/
  run : γ → List Bool →. β
  /-- For each condition, no program is a proper prefix of another. -/
  prefixFree : ∀ z, IsPrefixFree {q | (run z q).Dom}
  /-- The map is partial computable. -/
  comp : Partrec₂ run
```

```lean
/-- The prefix machine obtained by fixing the condition. -/
def fix (z : γ) : PrefixMachine β where
  run := W.run z
  prefixFree := W.prefixFree z
  comp := W.comp.comp (Computable.const z) Computable.id
```

```lean
/-- Conditional prefix complexity: the length of a shortest program producing `y` under the
condition `z`. -/
noncomputable def K (z : γ) (y : β) : ℕ∞ := (W.fix z).KP y
```

```lean
theorem K_le {z : γ} {q : List Bool} {y : β} (h : y ∈ W.run z q) : W.K z y ≤ q.length
```

```lean
theorem exists_eq_K {z : γ} {y : β} (hK : W.K z y ≠ ⊤) :
    ∃ q, y ∈ W.run z q ∧ (q.length : ℕ∞) = W.K z y
```

```lean
/-- A conditional prefix machine is *optimal* when its complexity is, up to an additive constant,
at most that of every conditional prefix machine. -/
def Optimal : Prop := ∀ W' : CondPrefixMachine γ β, ∃ c : ℕ, ∀ z y, W.K z y ≤ W'.K z y + c
```

```lean
theorem primrec_decide_prefix : Primrec₂ fun (h l : List Bool) => decide (h <+: l)
```

```lean
/-- The word `q'` is comparable with `q`, different from it, and has halted (as input `(z, q')`
of the code `c`) within `s` steps. -/
def clashAt (c : Code) (s : ℕ) (z : γ) (q q' : List Bool) : Bool :=
  !decide (q' = q) && ((decide (q' <+: q) || decide (q <+: q')) &&
    (Code.evaln s c (encode (z, q'))).isSome)
```

```lean
/-- Some word comparable with `q` and different from it has halted (as input `(z, ·)` of the code
`c`) within `s` steps. -/
def clash (c : Code) (s : ℕ) (z : γ) (q : List Bool) : Bool :=
  (List.range s).any fun i => (decode (α := List Bool) i).elim false (clashAt c s z q)
```

```lean
/-- The output of `c` on `(z, q)` after `s` steps, provided no comparable word has halted. -/
def stage (c : Code) (s : ℕ) (z : γ) (q : List Bool) : Option β :=
  bif clash c s z q then none else (Code.evaln s c (encode (z, q))).bind decode
```

```lean
theorem clash_eq_true {c : Code} {s : ℕ} {z : γ} {q q' : List Bool} {v : ℕ}
    (hv : Code.evaln s c (encode (z, q')) = some v) (hne : q' ≠ q)
    (hcmp : q' <+: q ∨ q <+: q') : clash c s z q = true
```

```lean
theorem stage_eq_some {c : Code} {s : ℕ} {z : γ} {q : List Bool} {y : β} :
    stage (β := β) c s z q = some y ↔
      clash c s z q = false ∧ ∃ v, Code.evaln s c (encode (z, q)) = some v ∧ decode v = some y
```

```lean
theorem stage_unique {c : Code} {s s' : ℕ} {z : γ} {q : List Bool} {y y' : β}
    (h : stage c s z q = some y) (h' : stage c s' z q = some y') : y = y'
```

```lean
/-- The trimmed function: `q ↦ y` if at some stage `c` has output `y` on `(z, q)` and no word
comparable with `q` has halted. -/
def run (c : Code) (z : γ) (q : List Bool) : Part β := Nat.rfindOpt fun s => stage c s z q
```

```lean
theorem mem_run {c : Code} {z : γ} {q : List Bool} {y : β} :
    y ∈ run c z q ↔ ∃ s, stage c s z q = some y
```

```lean
/-- Trimming always yields a prefix-free domain. -/
theorem isPrefixFree_dom_run (c : Code) (z : γ) :
    IsPrefixFree {q | (run (β := β) c z q).Dom}
```

```lean
/-- Trimming keeps every program of a function that already has prefix-free domains. -/
theorem mem_run_of_code {W : CondPrefixMachine γ β} {c : Code}
    (hc : ∀ a : γ × List Bool, Code.eval c (encode a) = (W.run a.1 a.2).map encode) {z : γ}
    {q : List Bool} {y : β} (h : y ∈ W.run z q) : y ∈ run c z q
```

```lean
theorem primrec_clashAt : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
    clashAt d.1.1.1 d.1.1.2.1 d.1.1.2.2.1 d.1.1.2.2.2 d.2
```

```lean
theorem primrec_clash : Primrec fun a : Code × ℕ × γ × List Bool =>
    clash a.1 a.2.1 a.2.2.1 a.2.2.2
```

```lean
theorem primrec_stage : Primrec fun a : Code × ℕ × γ × List Bool =>
    stage (β := β) a.1 a.2.1 a.2.2.1 a.2.2.2
```

```lean
/-- Stage `s` of the universal machine on the program `p = 0ⁿ1q`: the trimmed `n`-th partial
recursive function on `(z, q)`. -/
def univStage (zp : γ × List Bool) (s : ℕ) : Option β :=
  bif decide (zp.2.findIdx id < zp.2.length) then
    Trim.stage (ofNat Code (zp.2.findIdx id)) s zp.1 (zp.2.drop (zp.2.findIdx id + 1))
  else none
```

```lean
theorem computable₂_univStage : Computable₂ (univStage (γ := γ) (β := β))
```

```lean
/-- The run of the universal conditional machine. -/
def univRun (z : γ) (p : List Bool) : Part β := Nat.rfindOpt (univStage (z, p))
```

```lean
theorem mem_univRun {z : γ} {p : List Bool} {y : β} :
    y ∈ univRun z p ↔ p.findIdx id < p.length ∧
      y ∈ Trim.run (ofNat Code (p.findIdx id)) z (p.drop (p.findIdx id + 1))
```

```lean
theorem findIdx_replicate_false_append (n : ℕ) (q : List Bool) :
    (List.replicate n false ++ true :: q).findIdx id = n
```

```lean
theorem isPrefixFree_dom_univRun (z : γ) : IsPrefixFree {p | (univRun (β := β) z p).Dom}
```

```lean
/-- The universal conditional prefix machine: the program `0ⁿ1q` runs the `n`-th partial recursive
function on `(z, q)`, trimmed to a prefix-free domain. -/
def universal (γ β : Type) [Primcodable γ] [Primcodable β] : CondPrefixMachine γ β where
  run := univRun
  prefixFree := isPrefixFree_dom_univRun
  comp := Partrec.rfindOpt computable₂_univStage
```

```lean
/-- **An optimal conditional prefix machine exists.** -/
theorem universal_optimal (γ β : Type) [Primcodable γ] [Primcodable β] :
    (universal γ β).Optimal
```

```lean
theorem exists_optimal (γ β : Type) [Primcodable γ] [Primcodable β] :
    ∃ W : CondPrefixMachine γ β, W.Optimal
```

```lean
theorem computable₂_free {R : γ → ℕ → Option ℕ} (hR : Computable₂ R) :
    Computable₂ fun z n => free (R z) n
```

```lean
/-- The Kraft–Chaitin allocation is computable uniformly in a parameter of the request stream. -/
theorem computable₂_code {R : γ → ℕ → Option ℕ} (hR : Computable₂ R) :
    Computable₂ fun z n => code (R z) n
```

```lean
/-- The conditional prefix machine of a request stream depending computably on the condition:
under the condition `z` it is the Kraft–Chaitin machine of the requests `r z`. -/
def ofRequests (r : γ → ℕ → Option (ℕ × β)) (hr : Computable₂ r) : CondPrefixMachine γ β where
  run z := requestRun (r z)
  prefixFree z := isPrefixFree_dom_requestRun (r z)
  comp := by
    have hcode : Computable₂ fun z n => code (lengths (r z)) n :=
      computable₂_code (Computable.option_map hr (Computable.fst.comp Computable.snd).to₂)
    have hf : Computable₂ fun (a : γ × List Bool) (n : ℕ) =>
        if code (lengths (r a.1)) n = some a.2 then (r a.1 n).map Prod.snd else none := by
      refine (Computable.cond
        (c := fun a : (γ × List Bool) × ℕ => decide (code (lengths (r a.1.1)) a.2 = some a.1.2))
        (Primrec.eq.decide.to_comp.comp
          (hcode.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.option_some.comp (Computable.snd.comp Computable.fst)))
        (Computable.option_map
          (hr.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.snd.comp Computable.snd).to₂)
        (Computable.const none)).of_eq fun a => ?_
      simp only [Bool.cond_decide]
    exact Partrec.rfindOpt hf
```

```lean
/-- **Conditional Kraft–Chaitin.** Under a condition `z` whose requests have total weight at most
`1`, every request `(k, y)` is honoured: `K z y ≤ k`. -/
theorem K_ofRequests_le {r : γ → ℕ → Option (ℕ × β)} (hr : Computable₂ r) {z : γ}
    (hsum : ∑' i, reqWeight (lengths (r z) i) ≤ 1) {n k : ℕ} {y : β} (h : r z n = some (k, y)) :
    (ofRequests r hr).K z y ≤ k
```

```lean
/-- A prefix machine as a conditional prefix machine that ignores its condition. -/
def PrefixMachine.toCond (V : PrefixMachine β) (γ : Type) [Primcodable γ] :
    CondPrefixMachine γ β where
  run _ := V.run
  prefixFree _ := V.prefixFree
  comp := V.comp.comp Computable.snd
```

```lean
/-- **Conditioning does not increase complexity**, up to an additive constant. -/
theorem K_le_KP (hW : W.Optimal) (V : PrefixMachine β) : ∃ c : ℕ, ∀ z y, W.K z y ≤ V.KP y + c
```

```lean
/-- An optimal conditional machine has a program for every output under every condition. -/
theorem K_lt_top (hW : W.Optimal) (z : γ) (y : β) : W.K z y < ⊤
```

```lean
/-- **`K(z | z) = O(1)`**: given `z`, an optimal conditional machine needs boundedly many bits to
output `z`. -/
theorem CondPrefixMachine.Optimal.K_self_le {W : CondPrefixMachine γ γ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z, W.K z z ≤ c
```

```lean
/-- Unconditional prefix complexity is unbounded on an infinite alphabet (by Kraft), in contrast
with `CondPrefixMachine.Optimal.K_self_le`. -/
theorem PrefixMachine.exists_lt_KP [Infinite β] (V : PrefixMachine β) (n : ℕ) :
    ∃ y, (n : ℕ∞) < V.KP y
```


## `SOA/Solomonoff/Convergence.lean`

```lean
theorem (binary alphabet)
```

```lean
noncomputable def pinskerGap (y t : ℝ) : ℝ :=
  y * log y - y * log t + (1 - y) * log (1 - y) - (1 - y) * log (1 - t) - 2 * (y - t) ^ 2
```

```lean
theorem hasDerivAt_pinskerGap (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (pinskerGap y) ((t - y) * (2 * t - 1) ^ 2 / (t * (1 - t))) t
```

```lean
theorem continuousOn_pinskerGap {y a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (pinskerGap y) (Set.Icc a b) := fun _ ht =>
  (hasDerivAt_pinskerGap y (ha.trans_le ht.1) (ht.2.trans_lt hb)).continuousAt.continuousWithinAt
```

```lean
theorem pinskerGap_zero : pinskerGap 0 = fun t => -log (1 - t) - 2 * t ^ 2
```

```lean
theorem pinskerGap_one : pinskerGap 1 = fun t => -log t - 2 * (1 - t) ^ 2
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
theorem sum_flatMap_append (f : List Bool → ℝ) (l : List (List Bool)) :
    ((l.flatMap fun w => [w ++ [false], w ++ [true]]).map f).sum =
      (l.map fun w => f (w ++ [false]) + f (w ++ [true])).sum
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


## `SOA/Solomonoff/Decomposition.lean`

```lean
/-- A prefix decoder with parameter `P`: on input `p` it has either decided nothing yet (`none`)
or decoded `x` from the first `k ≤ |p|` bits (`some (x, k)`), and then every input beginning with
those `k` bits decodes the same. -/
structure PrefixDecoder (P X : Type) [Primcodable P] [Primcodable X] where
  /-- The decoder's answer on a finite input. -/
  run : P → List Bool → Option (X × ℕ)
  le_length : ∀ a p x k, run a p = some (x, k) → k ≤ p.length
  stable : ∀ a p x k, run a p = some (x, k) → ∀ q, p.take k <+: q → run a q = some (x, k)
  comp : Computable₂ run
```

```lean
/-- A family of monotone machines, computable uniformly in the parameter. -/
structure ParamMachine (P α : Type) [Primcodable P] [Primcodable α] where
  /-- The output of machine `a` on a finite input. -/
  run : P → List Bool → List α
  mono : ∀ a p q, p <+: q → run a p <+: run a q
  comp : Computable₂ run
```

```lean
/-- The machine with parameter `a`. -/
def ParamMachine.toMono (L : ParamMachine P α) (a : P) : MonoMachine α where
  run := L.run a
  mono := L.mono a
  comp := L.comp.comp (Computable.const a) Computable.id
```

```lean
/-- The codewords decoding to `x`. -/
def codesOf (d : PrefixDecoder P X) (a : P) (x : X) : Set (List Bool) :=
  {q | d.run a q = some (x, q.length)}
```

```lean
/-- Total weight `Σ_{q decodes to x} 2^{-|q|}`. -/
noncomputable def weight (d : PrefixDecoder P X) (a : P) (x : X) : ℝ≥0∞ :=
  ∑' q : d.codesOf a x, (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length
```

```lean
/-- A decoder that has decided on a tape prefix decided on the first `k` bits. -/
theorem run_take_of_run_take {d : PrefixDecoder P X} {a : P} {ω : Tape} {n k : ℕ} {x : X}
    (h : d.run a (ω.take n) = some (x, k)) :
    k ≤ n ∧ ω.take k ∈ d.codesOf a x
```

```lean
/-- Two codewords read off the same tape coincide, with the same value. -/
theorem eq_of_take {d : PrefixDecoder P X} {a : P} {ω : Tape} {q q' : List Bool} {x x' : X}
    (hq : q ∈ d.codesOf a x) (hq' : q' ∈ d.codesOf a x') (h : ω.take q.length = q)
    (h' : ω.take q'.length = q') : q = q' ∧ x = x'
```

```lean
/-- The codewords of a prefix decoder form a prefix-free set. -/
theorem isPrefixFree_codes (d : PrefixDecoder P X) (a : P) :
    InformationTheory.IsPrefixFree {q | ∃ x, q ∈ d.codesOf a x}
```

```lean
/-- The tapes that begin with a codeword of `d` decoding to some `x`, followed by a tape in
`S x`. -/
def seqEvent (d : PrefixDecoder P X) (a : P) (S : X → Set Tape) : Set Tape :=
  {ω | ∃ q x, q ∈ d.codesOf a x ∧ ω.take q.length = q ∧ Tape.shift q.length ω ∈ S x}
```

```lean
theorem measurableSet_seqEvent (d : PrefixDecoder P X) (a : P) {S : X → Set Tape}
    (hS : ∀ x, MeasurableSet (S x)) : MeasurableSet (seqEvent d a S)
```

```lean
/-- **Consecutive tape segments are independent.** Reading a codeword of `d` and then a tape in
`S x` has probability `Σ_x weight d a x * μ (S x)`. -/
theorem tapeMeasure_seq (d : PrefixDecoder P X) (a : P) {S : X → Set Tape}
    (hS : ∀ x, MeasurableSet (S x)) :
    tapeMeasure (seqEvent d a S) = ∑' x, d.weight a x * tapeMeasure (S x)
```

```lean
theorem drop_prefix_drop {p q : List Bool} (hpq : p <+: q) {k : ℕ} (hk : k ≤ p.length) :
    p.drop k <+: q.drop k
```

```lean
/-- After the world `w` is decoded: read a bridge choice from `r`, then run the chosen life. -/
def afterWorld (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) (w : W)
    (r : List Bool) : List α :=
  match Bd.run w r with
  | some (some o, j) => L.run o (r.drop j)
  | _ => []
```

```lean
/-- Read a world, then a bridge choice, then run the chosen observer's life. -/
def compositeRun (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (p : List Bool) : List α :=
  match Wd.run () p with
  | some (w, k) => afterWorld Bd L w (p.drop k)
  | none => []
```

```lean
theorem afterWorld_of_run {w : W} {r : List Bool} {o : O} {j : ℕ}
    (h : Bd.run w r = some (some o, j)) : afterWorld Bd L w r = L.run o (r.drop j)
```

```lean
theorem afterWorld_eq_nil {w : W} {r : List Bool} (h : ∀ o j, Bd.run w r ≠ some (some o, j)) :
    afterWorld Bd L w r = []
```

```lean
theorem compositeRun_of_run {p : List Bool} {w : W} {k : ℕ} (h : Wd.run () p = some (w, k)) :
    compositeRun Wd Bd L p = afterWorld Bd L w (p.drop k)
```

```lean
theorem compositeRun_of_none {p : List Bool} (h : Wd.run () p = none) :
    compositeRun Wd Bd L p = []
```

```lean
theorem afterWorld_mono (w : W) {r r' : List Bool} (hr : r <+: r') :
    afterWorld Bd L w r <+: afterWorld Bd L w r'
```

```lean
theorem compositeRun_mono (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (p q : List Bool) (hpq : p <+: q) :
    compositeRun Wd Bd L p <+: compositeRun Wd Bd L q
```

```lean
theorem compositeRun_computable (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) : Computable (compositeRun Wd Bd L)
```

```lean
/-- The composite machine: world, then bridge, then life. -/
def composite (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) : MonoMachine α where
  run := compositeRun Wd Bd L
  mono := compositeRun_mono Wd Bd L
  comp := compositeRun_computable Wd Bd L
```

```lean
/-- The tapes whose world code decodes to a world in `E`. -/
def worldEvent (Wd : PrefixDecoder Unit W) (E : Set W) : Set Tape :=
  seqEvent Wd () fun w => {_ω | w ∈ E}
```

```lean
/-- The tapes on which, after the bridge code chosen in world `w`, observer `o`'s life produces
`h`. -/
def bridgeEvent (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) (h : List α) (w : W) :
    Set Tape :=
  seqEvent Bd w fun y => {ω | ∃ o, y = some o ∧ ω ∈ Produces (L.toMono o) h}
```

```lean
theorem take_add_drop (ω : Tape) (k m : ℕ) :
    (ω.take (k + m)).drop k = (Tape.shift k ω).take m
```

```lean
theorem exists_world_of_prefix {ω : Tape} {n : ℕ} {h : List α} (hh : h ≠ [])
    (hn : h <+: compositeRun Wd Bd L (ω.take n)) :
    ∃ w k, Wd.run () (ω.take n) = some (w, k)
```

```lean
theorem exists_observer_of_prefix {w : W} {r : List Bool} {h : List α} (hh : h ≠ [])
    (hn : h <+: afterWorld Bd L w r) : ∃ o j, Bd.run w r = some (some o, j)
```

```lean
theorem produces_composite_inter_worldEvent (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) {h : List α} (hh : h ≠ [])
    (E : Set W) :
    Produces (composite Wd Bd L) h ∩ worldEvent Wd E =
      seqEvent Wd () fun w => {ω | w ∈ E ∧ ω ∈ bridgeEvent Bd L h w}
```

```lean
theorem produces_composite_subset_worldEvent (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) {h : List α} (hh : h ≠ []) :
    Produces (composite Wd Bd L) h ⊆ worldEvent Wd univ
```

```lean
/-- The world measure: world `w` has the total weight of its codes. -/
noncomputable def worldMeasure [MeasurableSpace W] (Wd : PrefixDecoder Unit W) : Measure W :=
  Measure.sum fun w => Wd.weight () w • Measure.dirac w
```

```lean
/-- The bridge: in world `w`, observer `o` gets the total weight of the bridge codes naming it. -/
noncomputable def bridgeOf (Bd : PrefixDecoder W (Option O)) : SOA.General.Bridge W O :=
  ⟨fun w o => Bd.weight w (some o)⟩
```

```lean
/-- The life kernel: `K o h = M (life machine of o) h`. -/
noncomputable def lifeKernel (L : ParamMachine O α) : O → List α → ℝ≥0∞ :=
  fun o h => M (L.toMono o) h
```

```lean
theorem tapeMeasure_bridgeEvent [Fintype O] (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (h : List α) (w : W) :
    tapeMeasure (bridgeEvent Bd L h w) = ∑ o, (bridgeOf Bd).sel w o * lifeKernel L o h
```

```lean
/-- **Exact semimeasure, with a world event.** For nonempty `h`, the probability that the
composite outputs something beginning with `h` from a world in `E` is `General.joint`. -/
theorem tapeMeasure_produces_inter_worldEvent [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype O] (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) {h : List α} (hh : h ≠ []) {E : Set W} (hE : MeasurableSet E) :
    tapeMeasure (Produces (composite Wd Bd L) h ∩ worldEvent Wd E) =
      SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h E
```

```lean
/-- **Exact semimeasure.** For nonempty `h`, `M` of the composite machine is
`General.joint … h univ`. -/
theorem M_composite [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α)
    {h : List α} (hh : h ≠ []) :
    M (composite Wd Bd L) h =
      SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ
```

```lean
/-- **`General.post` is a conditional probability of a real machine.** -/
theorem post_eq_cond_composite [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α)
    {h : List α} (hh : h ≠ []) {E : Set W} (hE : MeasurableSet E) :
    SOA.General.post (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h E =
      tapeMeasure (Produces (composite Wd Bd L) h ∩ worldEvent Wd E) /
        M (composite Wd Bd L) h
```

```lean
/-- If `U` simulates the composite after the prefix `c`, then `U` dominates the `General`
mixture with constant `2⁻¹ ^ |c|`. -/
theorem Simulates.dominates_joint [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    {U : MonoMachine α} {Wd : PrefixDecoder Unit W} {Bd : PrefixDecoder W (Option O)}
    {L : ParamMachine O α} {c : List Bool} (hs : Simulates U (composite Wd Bd L) c)
    {h : List α} (hh : h ≠ []) :
    2⁻¹ ^ c.length * SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ ≤
      M U h
```

```lean
/-- **Every universal machine dominates the `General` mixture** of any computable world sampler,
bridge and life machine, with a constant independent of the history. -/
theorem Universal.dominates_joint [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    {U : MonoMachine α} (hU : Universal U) (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, h ≠ [] →
      C * SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ ≤ M U h
```

```lean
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
```

```lean
theorem weight_bitDecoder (P : Type) [Primcodable P] {X : Type} [Primcodable X] {f : Bool → X}
    (hf : Primrec f) (hinj : Function.Injective f) (a : P) (b : Bool) :
    (bitDecoder P hf).weight a (f b) = 2⁻¹
```

```lean
/-- A fair-coin world: one bit. -/
def coinWorld : PrefixDecoder Unit Bool := bitDecoder Unit Primrec.id
```

```lean
/-- A bridge that reads one bit `b` and chooses observer `b`, in every world. -/
def coinBridge : PrefixDecoder Bool (Option Bool) := bitDecoder Bool Primrec.option_some
```

```lean
/-- The life of observer `b`: it outputs `[b]`. -/
def constLife : ParamMachine Bool Bool where
  run o _ := [o]
  mono _ _ _ _ := List.prefix_refl _
  comp := (Primrec.list_cons.comp Primrec.fst (Primrec.const [])).to_comp.to₂
```

```lean
/-- The coin world composite: a fair coin, a fair choice of observer, who reports its name. -/
def coinComposite : MonoMachine Bool := composite coinWorld coinBridge constLife
```

```lean
/-- The composite's semimeasure computed by `M_composite` agrees with a direct count:
each one-letter history has probability `1/2`. -/
theorem M_coinComposite (b : Bool) : M coinComposite [b] = 2⁻¹
```

```lean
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
```


## `SOA/Solomonoff/DiscreteSemimeasure.lean`

```lean
theorem in sum form: the total weight `Σ 2^{-|q|}` of *all* programs for `x` on any prefix
  machine is at most `2 ^ c * 2^{-K x}`.
-/
```

```lean
theorem Partrec.exists_code_eval (hf : Partrec f) :
    ∃ c : Code, ∀ a, Code.eval c (encode a) = (f a).map encode
```

```lean
/-- The value of the partial computable `f` at `a`, if a fixed program for `f` finds it within
`s` steps. -/
noncomputable def stageEval (hf : Partrec f) (s : ℕ) (a : σ) : Option τ :=
  (Code.evaln s (Classical.choose (Partrec.exists_code_eval hf)) (encode a)).bind decode
```

```lean
theorem stageEval_sound {hf : Partrec f} {s : ℕ} {a : σ} {b : τ}
    (h : stageEval hf s a = some b) : b ∈ f a
```

```lean
theorem stageEval_complete {hf : Partrec f} {a : σ} {b : τ} (h : b ∈ f a) :
    ∃ s, stageEval hf s a = some b
```

```lean
theorem stageEval_mono {hf : Partrec f} {s s' : ℕ} {a : σ} {b : τ} (hss : s ≤ s')
    (h : stageEval hf s a = some b) : stageEval hf s' a = some b
```

```lean
/-- Stage values agree: `f` is single-valued. -/
theorem stageEval_unique {hf : Partrec f} {s s' : ℕ} {a : σ} {b b' : τ}
    (h : stageEval hf s a = some b) (h' : stageEval hf s' a = some b') : b = b'
```

```lean
theorem primrec_stageEval (hf : Partrec f) : Primrec₂ (stageEval hf)
```

```lean
/-- `Nat.rfindOpt` of a sequence whose defined values all agree returns that value. -/
theorem mem_rfindOpt_of_unique {τ : Type} {f : ℕ → Option τ}
    (huniq : ∀ {m n a b}, f m = some a → f n = some b → a = b) {a : τ} :
    a ∈ Nat.rfindOpt f ↔ ∃ n, f n = some a
```

```lean
theorem tsum_decode₂_elim {α : Type} [Encodable α] (g : α → ℝ≥0∞) :
    ∑' a : ℕ, (decode₂ α a).elim 0 g = ∑' x, g x
```

```lean
theorem natCast_div_le_div {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≤ c * b) :
    (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d
```

```lean
/-- The running maximum of a sequence of rationals `num / den`. -/
def runMax (g : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => if (runMax g n).1 * (g n).2 < (g n).1 * (runMax g n).2 then g n else runMax g n
```

```lean
theorem runMax_snd_ne_zero (n : ℕ) : (runMax g n).2 ≠ 0
```

```lean
theorem runMax_le_succ (n : ℕ) :
    ((runMax g n).1 : ℝ≥0∞) / (runMax g n).2 ≤
      ((runMax g (n + 1)).1 : ℝ≥0∞) / (runMax g (n + 1)).2
```

```lean
theorem le_runMax_succ (n : ℕ) :
    ((g n).1 : ℝ≥0∞) / (g n).2 ≤ ((runMax g (n + 1)).1 : ℝ≥0∞) / (runMax g (n + 1)).2
```

```lean
theorem runMax_le_iSup (n : ℕ) :
    ((runMax g n).1 : ℝ≥0∞) / (runMax g n).2 ≤ ⨆ i, ((g i).1 : ℝ≥0∞) / (g i).2
```

```lean
theorem computable₂_runMax {β : Type} [Primcodable β] {g : β → ℕ → ℕ × ℕ} (hg : Computable₂ g) :
    Computable₂ fun b n => runMax (g b) n
```

```lean
/-- **Suprema are lower semicomputable.** If `f b` is the supremum of a computable family of
rationals `num / den` with nonzero denominators, then `f` is lower semicomputable. -/
theorem LowerSemicomputable.of_iSup {β : Type} [Primcodable β] {f : β → ℝ≥0∞}
    {g : β → ℕ → ℕ × ℕ} (hg : Computable₂ g) (hpos : ∀ b i, (g b i).2 ≠ 0)
    (hf : ∀ b, f b = ⨆ i, ((g b i).1 : ℝ≥0∞) / (g b i).2) : LowerSemicomputable f
```

```lean
/-- Stage `⟨encode q, s⟩` of the approximation of `2^{-KP x}`: the weight `1 / 2^{|q|}` if `V` is
seen to output `x` on `q` within `s` steps, and `0` otherwise. -/
noncomputable def kpApprox (x : α) (i : ℕ) : ℕ × ℕ :=
  (decode (α := List Bool) i.unpair.1).elim (0, 1) fun q =>
    if stageEval V.comp i.unpair.2 q = some x then (1, 2 ^ q.length) else (0, 1)
```

```lean
theorem kpApprox_snd_ne_zero (x : α) (i : ℕ) : (V.kpApprox x i).2 ≠ 0
```

```lean
theorem computable₂_kpApprox : Computable₂ V.kpApprox
```

```lean
theorem twoPowNeg_KP_eq_iSup (x : α) :
    twoPowNeg (V.KP x) = ⨆ i, ((V.kpApprox x i).1 : ℝ≥0∞) / (V.kpApprox x i).2
```

```lean
/-- **`2^{-KP}` is lower semicomputable**, for every prefix machine. -/
theorem lowerSemicomputable_twoPowNeg_KP : LowerSemicomputable fun x => twoPowNeg (V.KP x)
```

```lean
/-- On a prefix machine, the programs for `x` have total weight at most the probability that
the associated monotone machine starts its output with `x`. -/
theorem tsum_programs_le_M (x : α) :
    ∑' q : List Bool, (if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) ≤ M V.toMono [x]
```

```lean
/-- `m` is a *universal* lower semicomputable discrete semimeasure: it is one, and it dominates
every other up to a constant factor. -/
def IsUniversalSemimeasure (m : α → ℝ≥0∞) : Prop :=
  LowerSemicomputable m ∧ ∑' x, m x ≤ 1 ∧
    ∀ μ : α → ℝ≥0∞, LowerSemicomputable μ → ∑' x, μ x ≤ 1 → ∃ c : ℕ, ∀ x, μ x ≤ 2 ^ c * m x
```

```lean
/-- **`2^{-K}` is a universal semimeasure**: for an optimal prefix machine `V`, the function
`x ↦ 2^{-V.KP x}` is lower semicomputable, sums to at most `1`, and dominates every lower
semicomputable discrete semimeasure. -/
theorem PrefixMachine.Optimal.isUniversalSemimeasure {V : PrefixMachine α} (hV : V.Optimal) :
    IsUniversalSemimeasure fun x => twoPowNeg (V.KP x)
```

```lean
/-- **Coding theorem, sum form.** For an optimal prefix machine `V` and any prefix machine `W`,
the total weight of all `W`-programs for `x` is at most `2 ^ c * 2^{-V.KP x}`. -/
theorem PrefixMachine.Optimal.tsum_programs_le {V : PrefixMachine α} (hV : V.Optimal)
    (W : PrefixMachine α) : ∃ c : ℕ, ∀ x, (open Classical in
      ∑' q : List Bool, (if x ∈ W.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0)) ≤
        2 ^ c * twoPowNeg (V.KP x)
```

```lean
/-- **Letter probabilities of a universal monotone machine form a universal semimeasure.** -/
theorem Universal.isUniversalSemimeasure_M_singleton {U : MonoMachine α} (hU : Universal U) :
    IsUniversalSemimeasure fun x => M U [x]
```


## `SOA/Solomonoff/KmStandard.lean`

```lean
theorem continuous_restrict_tape (n : ℕ) : Continuous fun (ω : Tape) (i : Fin n) => ω i
```

```lean
/-- A set of tapes defined by the first `n` bits is open. -/
theorem isOpen_setOf_take_mem (n : ℕ) (P : Set (List Bool)) : IsOpen {ω : Tape | ω.take n ∈ P}
```

```lean
/-- A set of tapes defined by the first `n` bits is closed. -/
theorem isClosed_setOf_take_mem (n : ℕ) (P : Set (List Bool)) :
    IsClosed {ω : Tape | ω.take n ∈ P}
```

```lean
/-- **Compactness of cylinder programs** (König's lemma for the binary tree). If `U` eventually
outputs `h` on every tape beginning with `q`, then it does so within a bounded number of further
input bits. -/
theorem describes_iff_exists_length {U : MonoMachine α} {q : List Bool} {h : List α} :
    Describes U q h ↔ ∃ N, ∀ w : List Bool, w.length = N → h <+: U.run (q ++ w)
```

```lean
/-- **`Describes U` is enumerable.** -/
theorem rePred_describes (U : MonoMachine α) :
    REPred fun a : List Bool × List α => Describes U a.1 a.2
```

```lean
/-- A monotone machine in the textbook sense, given by its enumerable input/output relation:
`rel p h` means that, having read at most the input `p`, the machine has written an output
beginning with `h`. -/
structure StdMonoMachine (α : Type) [Primcodable α] where
  /-- Having read at most `p`, the machine has written an output beginning with `h`. -/
  rel : List Bool → List α → Prop
  /-- The relation is enumerable. -/
  re : REPred fun a : List Bool × List α => rel a.1 a.2
  /-- Every output begins with the empty word. -/
  nil : ∀ p, rel p []
  /-- More input does not retract output. -/
  mono : ∀ {p p' : List Bool} {h : List α}, p <+: p' → rel p h → rel p' h
  /-- A prefix of the output written is output written. -/
  prefix_closed : ∀ {p : List Bool} {h h' : List α}, h' <+: h → rel p h → rel p h'
  /-- The outputs on one input are prefixes of a single (finite or infinite) sequence. -/
  consistent : ∀ {p : List Bool} {h h' : List α}, rel p h → rel p h' → h <+: h' ∨ h' <+: h
```

```lean
/-- Monotone complexity on a standard monotone machine: the length of a shortest input on which
the output begins with `h`. -/
noncomputable def Km (R : StdMonoMachine α) (h : List α) : ℕ∞ :=
  sInf ((fun p : List Bool => (p.length : ℕ∞)) '' {p | R.rel p h})
```

```lean
theorem Km_le {R : StdMonoMachine α} {p : List Bool} {h : List α} (hp : R.rel p h) :
    R.Km h ≤ p.length
```

```lean
theorem exists_eq_Km {R : StdMonoMachine α} {h : List α} (hK : R.Km h ≠ ⊤) :
    ∃ p, R.rel p h ∧ (p.length : ℕ∞) = R.Km h
```

```lean
/-- A standard monotone machine is *optimal* when its complexity is, up to an additive constant,
at most that of every standard monotone machine. The textbook `Km` is the complexity of an
optimal one. -/
def Optimal (R : StdMonoMachine α) : Prop :=
  ∀ R' : StdMonoMachine α, ∃ c : ℕ, ∀ h, R.Km h ≤ R'.Km h + c
```

```lean
/-- The cylinder programs of a total monotone machine form a standard monotone machine: its
output on the input `p` is everything `U` is bound to output on tapes beginning with `p`. -/
def MonoMachine.toStd (U : MonoMachine α) : StdMonoMachine α where
  rel := Describes U
  re := rePred_describes U
  nil _ _ _ := ⟨0, List.nil_prefix⟩
  mono := by
    intro p p' h hpp hD ω hω
    refine hD ω ?_
    rw [← Tape.take_take ω hpp.length_le, hω]
    exact (List.prefix_iff_eq_take.1 hpp).symm
  prefix_closed hh hD ω hω := (hD ω hω).imp fun _ hn => hh.trans hn
  consistent := by
    intro p h h' hD hD'
    obtain ⟨n, hn⟩ := hD (Tape.prepend p fun _ => false) (Tape.take_prepend _ _)
    obtain ⟨n', hn'⟩ := hD' (Tape.prepend p fun _ => false) (Tape.take_prepend _ _)
    exact List.prefix_or_prefix_of_prefix
      (hn.trans (U.run_take_prefix _ (le_max_left n n')))
      (hn'.trans (U.run_take_prefix _ (le_max_right n n')))
```

```lean
/-- The complexity of the standard machine of `U` is `Km U`, by definition. -/
theorem MonoMachine.Km_toStd (U : MonoMachine α) (h : List α) : U.toStd.Km h = Km U h
```

```lean
/-- `rel p h` has been enumerated within `s` steps. -/
noncomputable def seen (s : ℕ) (p : List Bool) (h : List α) : Bool :=
  (stageEval (f := fun a : List Bool × List α => Part.assert (R.rel a.1 a.2) fun _ => Part.some ())
    R.re s (p, h)).isSome
```

```lean
/-- Within `|w|` steps, `h` has been enumerated as output on some prefix of `w`. -/
noncomputable def ok (w : List Bool) (h : List α) : Bool :=
  (List.range (w.length + 1)).any fun j => R.seen w.length (w.take j) h
```

```lean
/-- The `i`-th candidate output on `w`. -/
noncomputable def candAt (w : List Bool) (i : ℕ) : List α :=
  (decode (α := List α) i).elim [] fun h => bif R.ok w h then h else []
```

```lean
/-- The longest of the first `i` candidate outputs on `w`. -/
noncomputable def runBest (w : List Bool) : ℕ → List α
  | 0 => []
  | i + 1 => if (runBest w i).length < (R.candAt w i).length then R.candAt w i else runBest w i
```

```lean
/-- The output of the total machine on the input word `w`: the longest output enumerated, within
`|w|` steps and among the first `|w|` candidates, on a prefix of `w`. -/
noncomputable def run (w : List Bool) : List α := R.runBest w w.length
```

```lean
theorem rel_of_seen {s : ℕ} {p : List Bool} {h : List α} (hs : R.seen s p h = true) :
    R.rel p h
```

```lean
theorem exists_seen {p : List Bool} {h : List α} (hr : R.rel p h) : ∃ s, R.seen s p h = true
```

```lean
theorem seen_mono {s s' : ℕ} {p : List Bool} {h : List α} (hss : s ≤ s')
    (hs : R.seen s p h = true) : R.seen s' p h = true
```

```lean
theorem ok_iff {w : List Bool} {h : List α} :
    R.ok w h = true ↔ ∃ j ≤ w.length, R.seen w.length (w.take j) h = true
```

```lean
theorem rel_of_ok {w : List Bool} {h : List α} (hok : R.ok w h = true) : R.rel w h
```

```lean
theorem ok_mono {w w' : List Bool} {h : List α} (hww : w <+: w') (hok : R.ok w h = true) :
    R.ok w' h = true
```

```lean
theorem rel_candAt (w : List Bool) (i : ℕ) : R.rel w (R.candAt w i)
```

```lean
theorem candAt_eq {w : List Bool} {i : ℕ} {h : List α} (hd : decode (α := List α) i = some h)
    (hok : R.ok w h = true) : R.candAt w i = h
```

```lean
theorem rel_runBest (w : List Bool) (i : ℕ) : R.rel w (R.runBest w i)
```

```lean
theorem length_candAt_le_runBest (w : List Bool) {i' i : ℕ} (h : i' < i) :
    (R.candAt w i').length ≤ (R.runBest w i).length
```

```lean
theorem runBest_eq (w : List Bool) (i : ℕ) :
    R.runBest w i = [] ∨ ∃ i' < i, R.runBest w i = R.candAt w i'
```

```lean
/-- Any candidate among the first `|w|` that is `ok` on `w` is a prefix of the output on `w`. -/
theorem prefix_run {w : List Bool} {i : ℕ} {h : List α} (hi : i < w.length)
    (hd : decode (α := List α) i = some h) (hok : R.ok w h = true) : h <+: R.run w
```

```lean
theorem run_mono (w w' : List Bool) (hww : w <+: w') : R.run w <+: R.run w'
```

```lean
theorem primrec_run : Primrec R.run
```

```lean
/-- A total monotone machine realising the standard monotone machine `R`. -/
noncomputable def toMono : MonoMachine α where
  run := R.run
  mono := run_mono
  comp := R.primrec_run.to_comp
```

```lean
/-- An input on which `R` outputs `h` is a cylinder program for `h` on `R.toMono`. -/
theorem describes_toMono {p : List Bool} {h : List α} (hr : R.rel p h) :
    Describes R.toMono p h
```

```lean
theorem Km_toMono_le (R : StdMonoMachine α) (h : List α) :
    SOA.Solomonoff.Km R.toMono h ≤ R.Km h
```

```lean
/-- A universal machine is at least as good as every standard monotone machine. -/
theorem Universal.Km_le_stdKm {U : MonoMachine α} (hU : Universal U) (R : StdMonoMachine α) :
    ∃ c : ℕ, ∀ h, Km U h ≤ R.Km h + c
```

```lean
/-- **The cylinder programs of a universal machine form an optimal standard monotone machine.** -/
theorem Universal.optimal_toStd {U : MonoMachine α} (hU : Universal U) : U.toStd.Optimal
```

```lean
/-- **`Km` is the textbook monotone complexity up to an additive constant**: for a universal `U`
and any optimal standard monotone machine `R`, `Km U` and `R.Km` differ by at most a constant. -/
theorem Universal.Km_le_and_le {U : MonoMachine α} (hU : Universal U) {R : StdMonoMachine α}
    (hR : R.Optimal) : ∃ c : ℕ, ∀ h, Km U h ≤ R.Km h + c ∧ R.Km h ≤ Km U h + c
```


## `SOA/Solomonoff/KraftChaitin.lean`

```lean
theorem

Kraft's inequality says that the lengths `ℓ i` of a prefix-free code satisfy `Σ 2^{-ℓ i} ≤ 1`
(Mathlib: `InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`). The
Kraft–Chaitin theorem is the effective converse: requests for codeword lengths can be served
*online*, each codeword chosen when its request arrives and never revised, as long as the
requested weight never exceeds `1`; and the resulting code is computable from the requests.
```

```lean
theorem is usually credited to Chaitin (1975) and, independently, Levin; the
free-list allocator is the textbook one. These attributions are from memory: the proof here was
written from the standard argument and has not been checked against the sources.
-/
```

```lean
/-- Two words are incomparable when neither is a prefix of the other. -/
def Incomp (a b : List Bool) : Prop := ¬a <+: b ∧ ¬b <+: a
```

```lean
theorem Incomp.symm {a b : List Bool} (h : Incomp a b) : Incomp b a := ⟨h.2, h.1⟩
```

```lean
/-- Extending one side of an incomparable pair keeps it incomparable. -/
theorem Incomp.of_prefix {u a b : List Bool} (h : Incomp u a) (hab : a <+: b) : Incomp u b
```

```lean
/-- Words that differ at a position are incomparable. -/
theorem incomp_of_getElem? {a b : List Bool} {i : ℕ} {x y : Bool} (ha : a[i]? = some x)
    (hb : b[i]? = some y) (hxy : x ≠ y) : Incomp a b
```

```lean
/-- The weight `2^{-ℓ}` of a request for length `ℓ`; a stage with no request weighs `0`. -/
noncomputable def reqWeight (o : Option ℕ) : ℝ≥0∞ := o.elim 0 fun ℓ => 2⁻¹ ^ ℓ
```

```lean
theorem reqWeight_none : reqWeight none = 0 := rfl
```

```lean
theorem reqWeight_some (ℓ : ℕ) : reqWeight (some ℓ) = 2⁻¹ ^ ℓ := rfl
```

```lean
/-- The total weight `Σ 2^{-|σ|}` of a list of words. -/
noncomputable def weight (F : List (List Bool)) : ℝ≥0∞ :=
  (F.map fun σ => (2⁻¹ : ℝ≥0∞) ^ σ.length).sum
```

```lean
theorem weight_nil : weight [] = 0 := rfl
```

```lean
theorem weight_cons (σ : List Bool) (F : List (List Bool)) :
    weight (σ :: F) = 2⁻¹ ^ σ.length + weight F
```

```lean
theorem weight_append (F G : List (List Bool)) :
    weight (F ++ G) = weight F + weight G
```

```lean
theorem inv_two_pow_succ_add_self (n : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n
```

```lean
/-- The words `σ1, σ01, …, σ0^{m-1}1`, longest first: what is left of the cylinder of `σ` after
`σ0^m` has been removed. -/
def split (σ : List Bool) (m : ℕ) : List (List Bool) :=
  ((List.range m).map fun j => σ ++ (List.replicate j false ++ [true])).reverse
```

```lean
theorem mem_split {σ τ : List Bool} {m : ℕ} :
    τ ∈ split σ m ↔ ∃ j < m, τ = σ ++ (List.replicate j false ++ [true])
```

```lean
theorem split_succ (σ : List Bool) (m : ℕ) :
    split σ (m + 1) = (σ ++ (List.replicate m false ++ [true])) :: split σ m
```

```lean
/-- The removed word and the pieces left over have the weight of the word that was split. -/
theorem weight_split (σ : List Bool) (m : ℕ) :
    weight (split σ m) + 2⁻¹ ^ (σ.length + m) = 2⁻¹ ^ σ.length
```

```lean
/-- A free list is sorted when its words have strictly decreasing lengths. -/
def Sorted (F : List (List Bool)) : Prop := F.Pairwise fun a b => b.length < a.length
```

```lean
/-- A free list is an antichain when distinct words in it are incomparable. -/
def Antichain (F : List (List Bool)) : Prop := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Incomp a b
```

```lean
theorem sorted_split (σ : List Bool) (m : ℕ) : Sorted (split σ m)
```

```lean
theorem Sorted.weight_add_le {F : List (List Bool)} (hF : Sorted F) {ℓ L : ℕ} (hℓL : ℓ ≤ L)
    (h : ∀ τ ∈ F, ℓ < τ.length ∧ τ.length ≤ L) : weight F + 2⁻¹ ^ L ≤ 2⁻¹ ^ ℓ
```

```lean
/-- **Distinct lengths.** A sorted free list all of whose words are longer than `ℓ` weighs less
than `2^{-ℓ}`. -/
theorem Sorted.weight_lt {F : List (List Bool)} (hF : Sorted F) {ℓ : ℕ}
    (h : ∀ τ ∈ F, ℓ < τ.length) : weight F < 2⁻¹ ^ ℓ
```

```lean
/-- Replacing the free word `σ` by the pieces of `σ` after removing `σ0^m` keeps the free list
sorted and an antichain; the new free words are incomparable with `σ0^m`; every new free word
extends an old one. -/
theorem transition {A B : List (List Bool)} {σ : List Bool} {m : ℕ}
    (hs : Sorted (A ++ σ :: B)) (ha : Antichain (A ++ σ :: B))
    (hA : ∀ τ ∈ A, σ.length + m < τ.length) :
    Sorted (A ++ (split σ m ++ B)) ∧ Antichain (A ++ (split σ m ++ B)) ∧
      (∀ τ ∈ A ++ (split σ m ++ B), Incomp τ (σ ++ List.replicate m false)) ∧
      ∀ τ ∈ A ++ (split σ m ++ B), ∃ a ∈ A ++ σ :: B, a <+: τ
```

```lean
/-- Serve one request from the free list `F`: the codeword (if the request is `some ℓ` and some
free word has length at most `ℓ`) and the new free list. -/
def step (F : List (List Bool)) : Option ℕ → Option (List Bool) × List (List Bool)
  | none => (none, F)
  | some ℓ =>
    match F.dropWhile fun σ => decide (ℓ < σ.length) with
    | [] => (none, F)
    | σ :: B => (some (σ ++ List.replicate (ℓ - σ.length) false),
        F.takeWhile (fun σ => decide (ℓ < σ.length)) ++ (split σ (ℓ - σ.length) ++ B))
```

```lean
theorem step_some_cases (F : List (List Bool)) (ℓ : ℕ) :
    ((∀ τ ∈ F, ℓ < τ.length) ∧ step F (some ℓ) = (none, F)) ∨
      ∃ A σ B m, F = A ++ σ :: B ∧ (∀ τ ∈ A, ℓ < τ.length) ∧ ℓ = σ.length + m ∧
        step F (some ℓ) = (some (σ ++ List.replicate m false), A ++ (split σ m ++ B))
```

```lean
/-- What one step does to a sorted antichain. -/
theorem step_spec {F : List (List Bool)} (hs : Sorted F) (ha : Antichain F) (o : Option ℕ) :
    Sorted (step F o).2 ∧ Antichain (step F o).2 ∧
      (∀ τ ∈ (step F o).2, ∃ a ∈ F, a <+: τ) ∧
      (∀ w, (step F o).1 = some w →
        o = some w.length ∧ (∃ a ∈ F, a <+: w) ∧ ∀ τ ∈ (step F o).2, Incomp τ w) ∧
      weight (step F o).2 + reqWeight ((step F o).1.map List.length) = weight F
```

```lean
/-- The free list before stage `n` of the request stream `r`. -/
def free (r : ℕ → Option ℕ) : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (step (free r n) (r n)).2
```

```lean
/-- The codeword the allocator gives to request `n` of the stream `r` (`none` if stage `n` has no
request, or the request does not fit). -/
def code (r : ℕ → Option ℕ) (n : ℕ) : Option (List Bool) := (step (free r n) (r n)).1
```

```lean
theorem sorted_antichain_free (r : ℕ → Option ℕ) (n : ℕ) :
    Sorted (free r n) ∧ Antichain (free r n)
```

```lean
theorem step_free_spec (r : ℕ → Option ℕ) (n : ℕ) :
    (∀ τ ∈ free r (n + 1), ∃ a ∈ free r n, a <+: τ) ∧
      (∀ w, code r n = some w →
        r n = some w.length ∧ (∃ a ∈ free r n, a <+: w) ∧ ∀ τ ∈ free r (n + 1), Incomp τ w) ∧
      weight (free r (n + 1)) + reqWeight ((code r n).map List.length) = weight (free r n)
```

```lean
/-- The answer to a request has the requested length. -/
theorem code_length {r : ℕ → Option ℕ} {n : ℕ} {w : List Bool} (h : code r n = some w) :
    r n = some w.length
```

```lean
/-- A codeword stays incomparable with every later free word. -/
theorem incomp_free_code {r : ℕ → Option ℕ} {i n : ℕ} {w : List Bool} (hin : i < n)
    (h : code r i = some w) : ∀ τ ∈ free r n, Incomp τ w
```

```lean
theorem incomp_code_of_lt {r : ℕ → Option ℕ} {i j : ℕ} {w w' : List Bool} (hij : i < j)
    (hi : code r i = some w) (hj : code r j = some w') : Incomp w w'
```

```lean
/-- **Prefix-freeness.** No codeword is a prefix of the codeword of another stage (in
particular, different stages get different codewords). This holds for every request stream. -/
theorem eq_of_code_prefix {r : ℕ → Option ℕ} {i j : ℕ} {w w' : List Bool}
    (hi : code r i = some w) (hj : code r j = some w') (hpre : w <+: w') : i = j
```

```lean
/-- The set of codewords is prefix-free. -/
theorem isPrefixFree_range_code (r : ℕ → Option ℕ) :
    InformationTheory.IsPrefixFree {w | ∃ n, code r n = some w}
```

```lean
/-- **Conservation of weight.** The free weight and the weight of the codewords given out so far
add up to `1`. -/
theorem weight_free_add_sum (r : ℕ → Option ℕ) (n : ℕ) :
    weight (free r n) + ∑ i ∈ Finset.range n, reqWeight ((code r i).map List.length) = 1
```

```lean
/-- **Kraft's inequality** for the codewords given out. -/
theorem sum_reqWeight_code_le_one (r : ℕ → Option ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, reqWeight ((code r i).map List.length) ≤ 1
```

```lean
theorem weight_free_le_one (r : ℕ → Option ℕ) (n : ℕ) : weight (free r n) ≤ 1
```

```lean
theorem reqWeight_code_le (r : ℕ → Option ℕ) (i : ℕ) :
    reqWeight ((code r i).map List.length) ≤ reqWeight (r i)
```

```lean
/-- A request is served exactly when it fits in the free weight. -/
theorem isSome_code_iff (r : ℕ → Option ℕ) (n : ℕ) :
    (code r n).isSome ↔ ∃ ℓ, r n = some ℓ ∧ 2⁻¹ ^ ℓ ≤ weight (free r n)
```

```lean
/-- **Kraft–Chaitin theorem**, combinatorial form. If the requests up to and including stage `n`
have total weight at most `1`, then request `n` is served. -/
theorem exists_code {r : ℕ → Option ℕ} {n ℓ : ℕ} (hn : r n = some ℓ)
    (hsum : ∑ i ∈ Finset.range (n + 1), reqWeight (r i) ≤ 1) : ∃ w, code r n = some w
```

```lean
/-- **Kraft–Chaitin theorem** for a sequence of lengths: if every partial Kraft sum of `ℓ` is at
most `1`, the allocator gives stage `n` a codeword of length `ℓ n`, and the codewords of
different stages are incomparable. -/
theorem exists_code_of_lengths {ℓ : ℕ → ℕ}
    (h : ∀ n, ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ ℓ i ≤ 1) :
    ∃ w : ℕ → List Bool, (∀ n, code (fun i => some (ℓ i)) n = some (w n)) ∧
      (∀ n, (w n).length = ℓ n) ∧ ∀ i j, w i <+: w j → i = j
```

```lean
/-- **Online.** The free list before stage `n` depends only on the requests before stage `n`. -/
theorem free_congr {r r' : ℕ → Option ℕ} {n : ℕ} (h : ∀ i < n, r i = r' i) :
    free r n = free r' n
```

```lean
/-- **Online.** The codeword of stage `n` depends only on the requests up to stage `n`. -/
theorem code_congr {r r' : ℕ → Option ℕ} {n : ℕ} (h : ∀ i ≤ n, r i = r' i) :
    code r n = code r' n
```

```lean
theorem primrec_replicate_false : Primrec fun j : ℕ => List.replicate j false
```

```lean
theorem primrec_split : Primrec₂ split
```

```lean
theorem primrec_step : Primrec₂ step
```

```lean
/-- The free lists of a computable request stream are computable. -/
theorem computable_free {r : ℕ → Option ℕ} (hr : Computable r) : Computable (free r)
```

```lean
/-- **Kraft–Chaitin, computability.** The codewords of a computable request stream are
computable. -/
theorem computable_code {r : ℕ → Option ℕ} (hr : Computable r) : Computable (code r)
```

```lean
/-- The lengths requested by a stream of requests `(k, x)`: "a program of length `k` for `x`". -/
def lengths {α : Type} (r : ℕ → Option (ℕ × α)) (n : ℕ) : Option ℕ := (r n).map Prod.fst
```

```lean
/-- The partial map sending the codeword of request `(k, x)` to `x`. -/
def requestRun {α : Type} (r : ℕ → Option (ℕ × α)) (q : List Bool) : Part α :=
  Nat.rfindOpt fun n => if code (lengths r) n = some q then (r n).map Prod.snd else none
```

```lean
theorem mem_requestRun {α : Type} {r : ℕ → Option (ℕ × α)} {q : List Bool} {x : α} :
    x ∈ requestRun r q ↔ ∃ n, code (lengths r) n = some q ∧ r n = some (q.length, x)
```

```lean
theorem isPrefixFree_dom_requestRun {α : Type} (r : ℕ → Option (ℕ × α)) :
    InformationTheory.IsPrefixFree {q | (requestRun r q).Dom}
```

```lean
theorem partrec_requestRun {α : Type} [Primcodable α] {r : ℕ → Option (ℕ × α)} (hr : Computable r) :
    Partrec (requestRun r)
```

```lean
/-- The prefix machine of a computable stream of requests `(k, x)`: its programs are the
codewords the Kraft–Chaitin allocator gives to the requests, and the program of request `(k, x)`
outputs `x`. -/
def ofRequests (r : ℕ → Option (ℕ × α)) (hr : Computable r) : PrefixMachine α where
  run := requestRun r
  prefixFree := isPrefixFree_dom_requestRun r
  comp := partrec_requestRun hr
```

```lean
/-- The programs of `ofRequests r` are exactly the codewords of served requests, and each has the
requested length and output. -/
theorem mem_run_ofRequests {r : ℕ → Option (ℕ × α)} {hr : Computable r} {q : List Bool} {x : α} :
    x ∈ (ofRequests r hr).run q ↔
      ∃ n, KraftChaitin.code (lengths r) n = some q ∧ r n = some (q.length, x)
```

```lean
/-- **Kraft–Chaitin theorem**, machine form. If the requests of a computable stream have total
weight at most `1`, then every request `(k, x)` in the stream is honoured: the machine
`ofRequests r` has a program of length `k` for `x`. -/
theorem exists_program_ofRequests {r : ℕ → Option (ℕ × α)} (hr : Computable r)
    (hsum : ∑' i, reqWeight (lengths r i) ≤ 1) {n k : ℕ} {x : α} (h : r n = some (k, x)) :
    ∃ q : List Bool, q.length = k ∧ x ∈ (ofRequests r hr).run q
```

```lean
/-- A request `(k, x)` in a stream of total weight at most `1` bounds the prefix complexity of `x`
on `ofRequests r` by `k`. -/
theorem KP_ofRequests_le {r : ℕ → Option (ℕ × α)} (hr : Computable r)
    (hsum : ∑' i, reqWeight (lengths r i) ≤ 1) {n k : ℕ} {x : α} (h : r n = some (k, x)) :
    (ofRequests r hr).KP x ≤ k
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


## `SOA/Solomonoff/Levin.lean`

```lean
/-- A table entry: an input word and the output word it currently owns. -/
abbrev Entry := List Bool × List Bool
```

```lean
/-- Each input word passes its output to both of its one-bit extensions. -/
def inherit (L : List Entry) : List Entry :=
  L.flatMap fun e => [(e.1 ++ [false], e.2), (e.1 ++ [true], e.2)]
```

```lean
theorem mem_inherit {L : List Entry} {e : Entry} :
    e ∈ inherit L ↔ ∃ e' ∈ L, ∃ b, e = (e'.1 ++ [b], e'.2)
```

```lean
theorem countP_inherit (φ : List Bool → Bool) (L : List Entry) :
    (inherit L).countP (fun e => φ e.2) = 2 * L.countP fun e => φ e.2
```

```lean
theorem length_inherit (L : List Entry) : (inherit L).length = 2 * L.length
```

```lean
theorem nodup_map_fst_inherit {L : List Entry} (h : (L.map Prod.fst).Nodup) :
    ((inherit L).map Prod.fst).Nodup
```

```lean
/-- Give the first `k` input words that own exactly `y` the output `x` instead. -/
def promote (k : ℕ) (y x : List Bool) : List Entry → List Entry
  | [] => []
  | e :: L =>
    if e.2 = y ∧ 0 < k then (e.1, x) :: promote (k - 1) y x L else e :: promote k y x L
```

```lean
theorem promote_cons_pos {k : ℕ} {y x : List Bool} {e : Entry} (L : List Entry)
    (h : e.2 = y ∧ 0 < k) : promote k y x (e :: L) = (e.1, x) :: promote (k - 1) y x L
```

```lean
theorem promote_cons_neg {k : ℕ} {y x : List Bool} {e : Entry} (L : List Entry)
    (h : ¬(e.2 = y ∧ 0 < k)) : promote k y x (e :: L) = e :: promote k y x L
```

```lean
theorem map_fst_promote (k : ℕ) (y x : List Bool) (L : List Entry) :
    (promote k y x L).map Prod.fst = L.map Prod.fst
```

```lean
theorem length_promote (k : ℕ) (y x : List Bool) (L : List Entry) :
    (promote k y x L).length = L.length
```

```lean
theorem mem_promote {k : ℕ} {y x : List Bool} {L : List Entry} {e : Entry}
    (he : e ∈ promote k y x L) : e ∈ L ∨ ((e.1, y) ∈ L ∧ e.2 = x)
```

```lean
theorem promote_self (k : ℕ) (y : List Bool) (L : List Entry) : promote k y y L = L
```

```lean
/-- Promotion does not change the count of a property that `y` and `x` share. -/
theorem countP_promote_of_eq (φ : List Bool → Bool) {y x : List Bool} (h : φ x = φ y) (k : ℕ)
    (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) = L.countP fun e => φ e.2
```

```lean
/-- Promotion moves `min k (number of owners of y)` words to a property that `x` has and `y`
lacks. -/
theorem countP_promote_gain (φ : List Bool → Bool) {y x : List Bool} (hx : φ x = true)
    (hy : φ y = false) (k : ℕ) (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) =
      L.countP (fun e => φ e.2) + min k (L.countP fun e => decide (e.2 = y))
```

```lean
/-- Promotion removes `min k (number of owners of y)` words from a property that `y` has and
`x` lacks. -/
theorem countP_promote_loss (φ : List Bool → Bool) {y x : List Bool} (hx : φ x = false)
    (hy : φ y = true) (k : ℕ) (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) + min k (L.countP fun e => decide (e.2 = y)) =
      L.countP fun e => φ e.2
```

```lean
theorem prefix_cases (y o : List Bool) :
    (if y <+: o then 1 else 0 : ℕ) = (if o = y then 1 else 0) +
      (if y ++ [false] <+: o then 1 else 0) + (if y ++ [true] <+: o then 1 else 0)
```

```lean
/-- The owners of exactly `y`, of an extension of `y ++ [false]` and of an extension of
`y ++ [true]` partition the owners of an extension of `y`. -/
theorem countP_prefix_eq (y : List Bool) (L : List Entry) :
    L.countP (fun e => decide (y <+: e.2)) =
      L.countP (fun e => decide (e.2 = y)) + L.countP (fun e => decide (y ++ [false] <+: e.2)) +
        L.countP (fun e => decide (y ++ [true] <+: e.2))
```

```lean
/-- The output owned by the input word `p` in the table `L` (`[]` if `p` is not a key). -/
def lookup (L : List Entry) (p : List Bool) : List Bool :=
  (L.map Prod.snd).getI (@List.idxOf _ instBEqOfDecidableEq p (L.map Prod.fst))
```

```lean
/-- Looking a word up in a table with distinct keys. -/
theorem lookup_eq {L : List Entry} (h : (L.map Prod.fst).Nodup) {p o : List Bool}
    (hp : (p, o) ∈ L) : lookup L p = o
```

```lean
theorem primrec_lookup : Primrec₂ lookup
```

```lean
/-- The string whose mass is topped up at stage `t`. Every string is requested at arbitrarily
late stages (`exists_req_eq`). -/
def req (t : ℕ) : List Bool := (Encodable.decode (α := List Bool) t.unpair.1).getD []
```

```lean
theorem exists_req_eq (x : List Bool) (N : ℕ) : ∃ t, N ≤ t ∧ req t = x
```

```lean
/-- The number of the `N` input words that `x` is entitled to at stage `t`:
`⌊(q x t).1 / (q x t).2 * N⌋`. -/
def target (t : ℕ) (x : List Bool) (N : ℕ) : ℕ := (q x t).1 * N / (q x t).2
```

```lean
/-- One stage: extend every input word by a bit, then promote words owned by the parent of the
requested string `req t` to `req t`, as many as it is entitled to and the parent can spare. -/
def step (t : ℕ) (L : List Entry) : List Entry :=
  promote (target q t (req t) (inherit L).length -
      (inherit L).countP fun e => decide (req t <+: e.2))
    (req t).dropLast (req t) (inherit L)
```

```lean
/-- The table at level `t`: every input word of length `t` with the output it owns. -/
def lev : ℕ → List Entry
  | 0 => [([], [])]
  | t + 1 => step q t (lev t)
```

```lean
/-- The run function of Levin's machine: look the input word up in the table of its level. -/
def run (p : List Bool) : List Bool := lookup (lev q p.length) p
```

```lean
theorem map_fst_step (t : ℕ) (L : List Entry) :
    (step q t L).map Prod.fst = (inherit L).map Prod.fst
```

```lean
theorem nodup_map_fst_lev (t : ℕ) : ((lev q t).map Prod.fst).Nodup
```

```lean
theorem mem_map_fst_lev {t : ℕ} {w : List Bool} : w ∈ (lev q t).map Prod.fst ↔ w.length = t
```

```lean
theorem length_lev (t : ℕ) : (lev q t).length = 2 ^ t
```

```lean
theorem run_eq {p o : List Bool} (h : (p, o) ∈ lev q p.length) : run q p = o
```

```lean
theorem mem_lev_run (p : List Bool) : (p, run q p) ∈ lev q p.length
```

```lean
theorem length_of_mem_lev {t : ℕ} {e : Entry} (h : e ∈ lev q t) : e.1.length = t
```

```lean
/-- Every entry of the next level extends an entry of this level, in input and in output. -/
theorem exists_of_mem_lev_succ {t : ℕ} {e : Entry} (h : e ∈ lev q (t + 1)) :
    ∃ p b o, (p, o) ∈ lev q t ∧ e.1 = p ++ [b] ∧ o <+: e.2
```

```lean
theorem run_prefix_run_append_singleton (p : List Bool) (b : Bool) :
    run q p <+: run q (p ++ [b])
```

```lean
theorem run_mono (p r : List Bool) (h : p <+: r) : run q p <+: run q r
```

```lean
theorem primrec_inherit : Primrec inherit
```

```lean
theorem promote_eq_foldl (k : ℕ) (y x : List Bool) (L : List Entry) (acc : List Entry) :
    (L.foldl (fun (s : ℕ × List Entry) (e : Entry) =>
      if e.2 = y ∧ 0 < s.1 then (s.1 - 1, s.2 ++ [(e.1, x)]) else (s.1, s.2 ++ [e]))
      (k, acc)).2 = acc ++ promote k y x L
```

```lean
theorem primrec_promote :
    Primrec fun a : ℕ × List Bool × List Bool × List Entry =>
      promote a.1 a.2.1 a.2.2.1 a.2.2.2
```

```lean
theorem primrec_req : Primrec req
```

```lean
theorem primrec_dropLast : Primrec (List.dropLast : List Bool → List Bool)
```

```lean
theorem primrec_decide_prefix :
    Primrec₂ fun (h l : List Bool) => decide (h <+: l)
```

```lean
theorem computable_step (hq : Computable₂ q) :
    Computable fun a : ℕ × List Entry => step q a.1 a.2
```

```lean
theorem computable_lev (hq : Computable₂ q) : Computable (lev q)
```

```lean
theorem computable_run (hq : Computable₂ q) : Computable (run q)
```

```lean
/-- The number of input words of length `t` whose output extends `z`. -/
def cnt (t : ℕ) (z : List Bool) : ℕ := (lev q t).countP fun e => decide (z <+: e.2)
```

```lean
/-- The number of input words of length `t` whose output is exactly `y`: the words that `y` can
still pass on to its children. -/
def free (t : ℕ) (y : List Bool) : ℕ := (lev q t).countP fun e => decide (e.2 = y)
```

```lean
theorem cnt_zero {z : List Bool} (hz : z ≠ []) : cnt q 0 z = 0
```

```lean
theorem cnt_eq_free_add (t : ℕ) (y : List Bool) :
    cnt q t y = free q t y + cnt q t (y ++ [false]) + cnt q t (y ++ [true])
```

```lean
theorem prefix_dropLast_iff {z x : List Bool} (h : z ≠ x) : z <+: x ↔ z <+: x.dropLast
```

```lean
theorem cnt_succ_of_ne {t : ℕ} {z : List Bool} (h : z ≠ req t) :
    cnt q (t + 1) z = 2 * cnt q t z
```

```lean
theorem dropLast_ne {x : List Bool} (hx : x ≠ []) : x ≠ x.dropLast := fun h => by
  have := congrArg List.length h
  rw [List.length_dropLast] at this
  have := List.length_pos_iff.2 hx
  omega
```

```lean
theorem cnt_succ_req {t : ℕ} (hx : req t ≠ []) :
    cnt q (t + 1) (req t) = 2 * cnt q t (req t) +
      min (target q t (req t) (2 ^ (t + 1)) - 2 * cnt q t (req t))
        (2 * free q t (req t).dropLast)
```

```lean
theorem free_succ_req {t : ℕ} (hx : req t ≠ []) :
    free q (t + 1) (req t).dropLast +
      min (target q t (req t) (2 ^ (t + 1)) - 2 * cnt q t (req t))
        (2 * free q t (req t).dropLast) = 2 * free q t (req t).dropLast
```

```lean
/-- The requested string never exceeds its entitlement by being topped up. -/
theorem cnt_succ_req_le {t : ℕ} (hx : req t ≠ []) :
    cnt q (t + 1) (req t) ≤ max (2 * cnt q t (req t)) (target q t (req t) (2 ^ (t + 1)))
```

```lean
/-- After a top-up, either the requested string has its full entitlement, or its parent has
nothing left to give: all of the parent's words belong to its two children. -/
theorem target_le_or_cnt_eq {t : ℕ} (hx : req t ≠ []) :
    target q t (req t) (2 ^ (t + 1)) ≤ cnt q (t + 1) (req t) ∨
      cnt q (t + 1) (req t).dropLast = cnt q (t + 1) ((req t).dropLast ++ [false]) +
        cnt q (t + 1) ((req t).dropLast ++ [true])
```

```lean
/-- **Levin's machine** for a computable family `q` of rational lower approximations
`(q x t).1 / (q x t).2`: at stage `t` it distributes the `2 ^ t` input words of length `t` among
the output strings so that the share of each string follows its approximation. -/
def levinMachine {q : List Bool → ℕ → ℕ × ℕ} (hq : Computable₂ q) : MonoMachine Bool where
  run := run q
  mono := run_mono q
  comp := computable_run hq
```

```lean
theorem prefixCount_levinMachine (z : List Bool) (t : ℕ) :
    prefixCount (levinMachine hq) z t = cnt q t z
```

```lean
/-- The mass of `z` in Levin's machine is the limit of its shares of the input words. -/
theorem M_levinMachine (z : List Bool) :
    M (levinMachine hq) z = ⨆ t, (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t
```

```lean
theorem cnt_mul_le_M (z : List Bool) (t : ℕ) :
    (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t ≤ M (levinMachine hq) z
```

```lean
theorem monotone_cnt_mul (z : List Bool) : Monotone fun t => (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t
```

```lean
/-- `⌊a/d · 2ⁿ⌋ / 2ⁿ ≤ a/d < (⌊a/d · 2ⁿ⌋ + 1) / 2ⁿ`, in `ℝ≥0∞`, for a finite fraction. -/
theorem floor_bounds (a d n : ℕ) (h : (a : ℝ≥0∞) / d ≠ ⊤) :
    ((a * 2 ^ n / d : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n ≤ (a : ℝ≥0∞) / d ∧
      (a : ℝ≥0∞) / d < (((a * 2 ^ n / d : ℕ) : ℝ≥0∞) + 1) * 2⁻¹ ^ n
```

```lean
theorem approx_le (x : List Bool) (n : ℕ) : ((q x n).1 : ℝ≥0∞) / (q x n).2 ≤ ν x
```

```lean
theorem approx_ne_top (x : List Bool) (n : ℕ) : ((q x n).1 : ℝ≥0∞) / (q x n).2 ≠ ⊤
```

```lean
theorem two_mul_cast_mul (c t : ℕ) :
    ((2 * c : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) = (c : ℝ≥0∞) * 2⁻¹ ^ t
```

```lean
/-- No nonempty string ever holds more than its mass. -/
theorem cnt_mul_le {z : List Bool} (hz : z ≠ []) (t : ℕ) :
    (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t ≤ ν z
```

```lean
theorem M_levinMachine_le {z : List Bool} (hz : z ≠ []) : M (levinMachine hq) z ≤ ν z
```

```lean
/-- The inductive step of Levin's theorem: if the parent `y` holds at least the mass of its two
children, then the child `y ++ [b]` reaches its full mass. Otherwise its approximations
eventually exceed its share by a fixed margin, so at every late request the parent must have
run out of words; but then the parent's mass is at most the child's share plus the sibling's
mass, which is too little. -/
theorem le_M_levinMachine_append (y : List Bool) (b : Bool)
    (hpar : ν (y ++ [b]) + ν (y ++ [!b]) ≤ M (levinMachine hq) y) :
    ν (y ++ [b]) ≤ M (levinMachine hq) (y ++ [b])
```

```lean
theorem -/
```

```lean
/-- A semimeasure on bit strings is bounded by its value at the empty string. -/
theorem le_nil_of_superadditive {ν : List Bool → ℝ≥0∞}
    (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) (x : List Bool) : ν x ≤ ν []
```

```lean
/-- **Levin's theorem** (the converse half of Müller's Theorem 2.4). Every lower semicomputable
semimeasure `ν` on bit strings is the semimeasure of a monotone machine, on all nonempty
strings. At the empty string `M T [] = 1` for every machine, while `ν []` may be smaller. -/
theorem exists_monoMachine_M_eq_of_ne_nil {ν : List Bool → ℝ≥0∞} (hν : LowerSemicomputable ν)
    (hnil : ν [] ≤ 1) (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) :
    ∃ T : MonoMachine Bool, ∀ x, x ≠ [] → M T x = ν x
```

```lean
/-- **Levin's theorem**, normalised form: a lower semicomputable semimeasure with `ν [] = 1` is
exactly `M T` for a monotone machine `T`. -/
theorem exists_monoMachine_M_eq {ν : List Bool → ℝ≥0∞} (hν : LowerSemicomputable ν)
    (hnil : ν [] = 1) (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) :
    ∃ T : MonoMachine Bool, M T = ν
```

```lean
/-- **The semimeasures of monotone machines are exactly the lower semicomputable semimeasures**
with value `1` at the empty string (Zvonkin–Levin). -/
theorem exists_monoMachine_M_eq_iff {ν : List Bool → ℝ≥0∞} :
    (∃ T : MonoMachine Bool, M T = ν) ↔
      LowerSemicomputable ν ∧ ν [] = 1 ∧ ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x
```

```lean
theorem provides one. -/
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
lemma two_pow_mul_inv_two_pow (k : ℕ) (x : ℝ≥0∞) : 2 ^ k * (2⁻¹ ^ k * x) = x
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


## `SOA/Solomonoff/Merging.lean`

```lean
theorem of `SOA.Solomonoff.Convergence` and its almost-sure form in
`SOA.Solomonoff.Muller.AlmostSure` concern the prediction of the *next bit* along the realised
sequence. The files imported here extend this to predictions about the whole future.
```

```lean
theorem on the Cantor space
  (`ae_tendsto_cylAverage`).
* `SOA.Solomonoff.Merging.BlackwellDubins`: merging of opinions for binary sequences. If
  `P ≪ Q`, the conditional distributions given the first `n` bits merge in total variation,
  `P`-almost surely (`ae_tendsto_condVariation`); the hypothesis cannot be dropped
  (`not_ae_tendsto_condVariation_dirac`).
* `SOA.Solomonoff.Merging.Semimeasure`: a semimeasure that dominates a measure predicts the
  next `k` bits as the measure does, asymptotically and uniformly in `k` (`ae_mergesAlong`), and
  asymptotically leaks no mass over any horizon (`ae_tendsto_measurePart_div`).
* `SOA.Solomonoff.Merging.Muller`: Müller's Lemma 4.3 and Theorems 4.4 and 5.2 (*Law without
  law*, Quantum 4, 301 (2020)) for continuations of every length, for a universal `M`, for the
  algorithmic prior, and for every lower semicomputable measure.
```

```lean
theorem bounds the summed expected squared errors by
`log (1/c) / 2`; the analogous bound for `k`-step predictions (by a block chain rule for the
relative entropy and Pinsker's inequality on `2^k` outcomes) is not formalised.
-/
```


## `SOA/Solomonoff/Merging/BlackwellDubins.lean`

```lean
theorem of Blackwell and Dubins (*Merging of opinions with increasing information*,
Ann. Math. Statist. 33 (1962); the statement is the standard one, the paper was not consulted),
for binary sequences. The supremum is over all events, so it covers predictions about every
finite or infinite stretch of the future at once.
```

```lean
theorem (`ae_tendsto_cylAverage`) these tend to
`|f z - D_N|` and to `|D_N - f z|` as `n → ∞`, and `D_N → f z` as `N → ∞`; so the numerator tends
to `0` (`ae_tendsto_densityGap`). The denominator tends to `f z`, which is positive for
`P`-almost every `z`.
```

```lean
/-- The total variation distance between the conditional distributions of `P` and `Q`, given
that the sequence begins with `x`: the supremum of `|P(A | x) - Q(A | x)|` over events `A`. -/
noncomputable def condVariation (P Q : Measure Tape) (x : List Bool) : ℝ :=
  ⨆ A : {A : Set Tape // MeasurableSet A}, |P[|cyl x].real A - Q[|cyl x].real A|
```

```lean
theorem abs_cond_sub_le_one (A : Set Tape) : |P[|cyl x].real A - Q[|cyl x].real A| ≤ 1
```

```lean
theorem condVariation_nonneg : 0 ≤ condVariation P Q x
```

```lean
theorem condVariation_le_one : condVariation P Q x ≤ 1
```

```lean
/-- `condVariation` bounds the difference of the two conditional probabilities of every event. -/
theorem abs_cond_sub_le_condVariation {A : Set Tape} (hA : MeasurableSet A) :
    |P[|cyl x].real A - Q[|cyl x].real A| ≤ condVariation P Q x
```

```lean
theorem cond_cyl_real_apply (P : Measure Tape) (x : List Bool) (A : Set Tape) :
    P[|cyl x].real A = (P.real (cyl x))⁻¹ * P.real (cyl x ∩ A)
```

```lean
/-- The density `dP/dQ`, as a real function. -/
noncomputable def density (P Q : Measure Tape) (ω : Tape) : ℝ := (P.rnDeriv Q ω).toReal
```

```lean
/-- The `Q`-average, over the cylinder of `x`, of the distance between the density `dP/dQ` and
its average over that cylinder. -/
noncomputable def densityGap (P Q : Measure Tape) (x : List Bool) : ℝ :=
  cylAverage Q (fun ω => |density P Q ω - cylAverage Q (density P Q) x|) x
```

```lean
theorem densityGap_nonneg (P Q : Measure Tape) (x : List Bool) : 0 ≤ densityGap P Q x
```

```lean
theorem integrable_density {P Q : Measure Tape} [IsFiniteMeasure P] :
    Integrable (density P Q) Q
```

```lean
/-- The average of the density over a cylinder is the ratio of the two measures of it. -/
theorem cylAverage_density (hPQ : P ≪ Q) (x : List Bool) :
    cylAverage Q (density P Q) x = P.real (cyl x) / Q.real (cyl x)
```

```lean
/-- The conditional probabilities of an event under `P` and under `Q` differ by at most the
relative oscillation of the density `dP/dQ` on the cylinder. -/
theorem abs_cond_sub_le (hPQ : P ≪ Q) {x : List Bool} (hx : P (cyl x) ≠ 0) {A : Set Tape}
    (hA : MeasurableSet A) :
    |P[|cyl x].real A - Q[|cyl x].real A| ≤
      densityGap P Q x / cylAverage Q (density P Q) x
```

```lean
/-- The oscillation of the density on the cylinders shrinking to `z` tends to `0`, for almost
every `z`. -/
theorem ae_tendsto_densityGap :
    ∀ᵐ z ∂Q, Tendsto (fun n => densityGap P Q (z.take n)) atTop (𝓝 0)
```

```lean
/-- **Merging of opinions** (Blackwell–Dubins), for binary sequences. If `P ≪ Q`, then for
`P`-almost every sequence `z` the conditional distributions of `P` and of `Q` given the first
`n` bits of `z` merge in total variation. -/
theorem ae_tendsto_condVariation (hPQ : P ≪ Q) :
    ∀ᵐ z ∂P, Tendsto (fun n => condVariation P Q (z.take n)) atTop (𝓝 0)
```

```lean
/-- Two point masses at different sequences never merge: along the sequence carrying `P`, the
total variation distance of the conditionals is `1` from the first bit on. So the hypothesis
`P ≪ Q` of `ae_tendsto_condVariation` cannot be dropped. -/
theorem not_ae_tendsto_condVariation_dirac :
    ¬ ∀ᵐ z ∂(Measure.dirac fun _ => false : Measure Tape),
      Tendsto (fun n => condVariation (Measure.dirac fun _ => false)
        (Measure.dirac fun _ => true) (z.take n)) atTop (𝓝 0)
```


## `SOA/Solomonoff/Merging/Density.lean`

```lean
theorem

The events about the first `n` bits of an infinite bit sequence form a filtration,
`prefixFiltration`. Conditional expectation given the first `n` bits is the average over the
cylinder of those bits (`condExp_prefixFiltration`), so Mathlib's martingale convergence theorem
(`MeasureTheory.Integrable.tendsto_ae_condExp`, Lévy's upward theorem) becomes a statement with
no conditional expectation in it: for an integrable `g`, the averages of `g` over the cylinders
shrinking to `z` converge to `g z` for almost every `z` (`ae_tendsto_cylAverage`). This is the
Lebesgue differentiation theorem for the Cantor space, for an arbitrary finite measure.
```

```lean
theorem cyl_take (ω : Tape) (n : ℕ) : cyl (ω.take n) = {ω' | ω'.take n = ω.take n}
```

```lean
theorem mem_cyl_take (ω : Tape) (n : ℕ) : ω ∈ cyl (ω.take n)
```

```lean
theorem cyl_eq_of_length {x : List Bool} {n : ℕ} (hx : x.length = n) :
    cyl x = {ω | ω.take n = x}
```

```lean
theorem cyl_append_subset (x y : List Bool) : cyl (x ++ y) ⊆ cyl x
```

```lean
theorem disjoint_cyl_of_length_eq {x y : List Bool} (hl : x.length = y.length) (hxy : x ≠ y) :
    Disjoint (cyl x) (cyl y)
```

```lean
/-- Almost every sequence lies only in cylinders of positive measure. -/
theorem ae_forall_measure_cyl_ne_zero (P : Measure Tape) :
    ∀ᵐ ω ∂P, ∀ n, P (cyl (ω.take n)) ≠ 0
```

```lean
/-- The filtration on infinite bit sequences whose `n`-th σ-algebra consists of the events about
the first `n` bits. -/
def prefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace Tape) where
  seq n := MeasurableSpace.comap (fun ω : Tape => ω.take n) ⊤
  mono' n m hnm s := by
    rintro ⟨S, -, rfl⟩
    refine ⟨{w | w.take n ∈ S}, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Tape.take_take ω hnm]
  le' n s := by
    rintro ⟨S, -, rfl⟩
    exact measurableSet_take_mem n S
```

```lean
theorem measurableSet_prefixFiltration_iff {n : ℕ} {s : Set Tape} :
    MeasurableSet[prefixFiltration n] s ↔ ∃ S : Set (List Bool), s = {ω | ω.take n ∈ S}
```

```lean
/-- A function of the first `n` bits is measurable for the `n`-th σ-algebra. -/
theorem stronglyMeasurable_prefixFiltration_comp_take (G : List Bool → ℝ) (n : ℕ) :
    StronglyMeasurable[prefixFiltration n] fun ω : Tape => G (ω.take n)
```

```lean
/-- The first `n` bits of every sequence together generate the whole σ-algebra. -/
theorem iSup_prefixFiltration :
    ⨆ n, prefixFiltration n = (inferInstance : MeasurableSpace Tape)
```

```lean
/-- A function of the first `n` bits is integrable for a finite measure. -/
theorem integrable_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ) :
    Integrable (fun ω : Tape => G (ω.take n)) Q
```

```lean
/-- The integral over an event about the first `n` bits is a sum over the words of length `n`. -/
theorem setIntegral_take_mem {g : Tape → ℝ} (hg : Integrable g Q) (n : ℕ)
    (S : Set (List Bool)) :
    ∫ ω in {ω | ω.take n ∈ S}, g ω ∂Q =
      ∑ x ∈ wordsOfLength n, if x ∈ S then ∫ ω in cyl x, g ω ∂Q else 0
```

```lean
/-- On the cylinder of a word of length `n`, a function of the first `n` bits is constant. -/
theorem setIntegral_cyl_comp_take (G : List Bool → ℝ) {x : List Bool} {n : ℕ}
    (hx : x.length = n) : ∫ ω in cyl x, G (ω.take n) ∂Q = G x * Q.real (cyl x)
```

```lean
/-- The integral of a function of the first `n` bits over an event about the first `n` bits. -/
theorem setIntegral_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ)
    (S : Set (List Bool)) :
    ∫ ω in {ω | ω.take n ∈ S}, G (ω.take n) ∂Q =
      ∑ x ∈ wordsOfLength n, if x ∈ S then G x * Q.real (cyl x) else 0
```

```lean
/-- The integral of a function of the first `n` bits is a sum over the words of length `n`. -/
theorem integral_comp_take [IsFiniteMeasure Q] (G : List Bool → ℝ) (n : ℕ) :
    ∫ ω, G (ω.take n) ∂Q = ∑ x ∈ wordsOfLength n, G x * Q.real (cyl x)
```

```lean
/-- The `Q`-average of `g` over the cylinder of `x` (and `0` if the cylinder is `Q`-null). -/
noncomputable def cylAverage (Q : Measure Tape) (g : Tape → ℝ) (x : List Bool) : ℝ :=
  (∫ ω in cyl x, g ω ∂Q) / Q.real (cyl x)
```

```lean
theorem cylAverage_nonneg {Q : Measure Tape} {g : Tape → ℝ} (hg : ∀ ω, 0 ≤ g ω) (x : List Bool) :
    0 ≤ cylAverage Q g x
```

```lean
theorem cylAverage_mul_measureReal (g : Tape → ℝ) (x : List Bool) :
    cylAverage Q g x * Q.real (cyl x) = ∫ ω in cyl x, g ω ∂Q
```

```lean
/-- If `g ≤ h + a` on the cylinder of `x`, the averages satisfy the same inequality. -/
theorem cylAverage_le_add_const {g h : Tape → ℝ} (hg : Integrable g Q) (hh : Integrable h Q)
    {a : ℝ} (ha : 0 ≤ a) {x : List Bool} (hle : ∀ ω ∈ cyl x, g ω ≤ h ω + a) :
    cylAverage Q g x ≤ cylAverage Q h x + a
```

```lean
/-- **Conditional expectation given the first `n` bits** is the average over the cylinder of
those bits. -/
theorem condExp_prefixFiltration {g : Tape → ℝ} (hg : Integrable g Q) (n : ℕ) :
    Q[g | prefixFiltration n] =ᵐ[Q] fun z => cylAverage Q g (z.take n)
```

```lean
/-- **Lévy's upward theorem on the Cantor space.** For an integrable `g`, the averages of `g`
over the cylinders shrinking to `z` converge to `g z`, for almost every `z`. -/
theorem ae_tendsto_cylAverage {g : Tape → ℝ} (hg : Integrable g Q) :
    ∀ᵐ z ∂Q, Tendsto (fun n => cylAverage Q g (z.take n)) atTop (𝓝 (g z))
```


## `SOA/Solomonoff/Merging/Muller.lean`

```lean
/-- Merging for all horizons contains the one-step statement of `PredictsAlong`. -/
theorem MergesAlong.predictsAlong {ν μ : List Bool → ℝ} {z : Tape} (h : MergesAlong ν μ z) :
    PredictsAlong ν μ z := fun b => h.tendsto_condWord_sub [b]
```

```lean
theorem condWord_toReal_M (U : MonoMachine Bool) (x y : List Bool) :
    condWord (fun x => (M U x).toReal) x y = (cond U x y).toReal
```

```lean
/-- **Solomonoff induction for continuations of every length** (Müller, Lemma 4.3, general
form). If the semimeasure `ν` dominates the measure `M T`, then along almost every output stream
of `T` the predictions of `ν` for the next `k` bits merge with the true conditional
probabilities, uniformly in `k`. -/
theorem ae_law_mergesAlong {ν : List Bool → ℝ} (hT : IsBitMeasure fun x => (M T x).toReal)
    (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * (M T x).toReal ≤ ν x) :
    ∀ᵐ z ∂T.law, MergesAlong ν (fun x => (M T x).toReal) z
```

```lean
/-- A universal `M` merges with every machine-computed measure, for all horizons. -/
theorem Universal.ae_law_mergesAlong_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, MergesAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- The algorithmic prior of a universal machine merges with every machine-computed measure, for
all horizons. -/
theorem Universal.ae_law_mergesAlong_algPrior (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- Asymptotic normalisation of a universal `M` for every horizon: along almost every stream of
a machine-computed measure, `M U` gives the continuations by `k` bits total probability tending
to `1`, uniformly in `k`. -/
theorem Universal.ae_law_eventually_sum_cond_ge (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ wordsOfLength k, (cond U (z.take n) y).toReal
```

```lean
/-- The law of a machine-computed measure is absolutely continuous with respect to the
algorithmic prior of a universal machine. -/
theorem Universal.law_absolutelyContinuous_algPriorMeasure (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) : T.law ≪ algPriorMeasure U
```

```lean
/-- **Merging of opinions for the algorithmic prior.** As measures on infinite sequences, the
algorithmic prior of a universal machine and any machine-computed measure merge in total
variation: along almost every stream of the latter, their conditional probabilities of *every*
event about the stream come together. -/
theorem Universal.ae_law_tendsto_condVariation_algPriorMeasure (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      Tendsto (fun n => condVariation T.law (algPriorMeasure U) (z.take n)) atTop (𝓝 0)
```

```lean
/-- **Emergence of objective reality for continuations of every length** (Müller,
Theorem 5.2; the setting is that of `emergence_of_objective_reality`). With `P₃ʳᵈ = M B`
probability one, the first-person predictions `P₁ˢᵗ` for the next `k` observations, made with
the algorithmic prior of a universal `U` or with `M U` itself, merge with the third-person
probabilities, uniformly in `k`; and as measures on sequences the algorithmic prior and `B.law`
merge in total variation. -/
theorem emergence_of_objective_reality_mergesAlong {B : MonoMachine Bool} (hU : Universal U)
    (hB : IsBitMeasure fun x => (M B x).toReal) :
    ∀ᵐ z ∂B.law,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M B x).toReal) z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (M B x).toReal) z ∧
      Tendsto (fun n => condVariation B.law (algPriorMeasure U) (z.take n)) atTop (𝓝 0)
```

```lean
/-- **Asymptotic computability of statistics for continuations of every length** (Müller,
Theorem 4.4). Let `U` be universal and simulate after the program `w` a machine `T` that
computes a measure. Then with probability at least `2^{-|w|}` under the algorithmic prior of
`U`, the predictions of the algorithmic prior (and of `M U`) for the next `k` bits merge with
those of `M T`, uniformly in `k`. -/
theorem Simulates.algPriorMeasure_mergesAlong_ge {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, MergesAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z ∧
        MergesAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- **Solomonoff induction and emergence of objective reality** (Müller, Lemma 4.3 and
Theorem 5.2) for an arbitrary lower semicomputable measure `μ` and continuations of every
length: with `μ`-probability one, the predictions of the algorithmic prior of a universal
machine, and those of its semimeasure `M U`, for the next `k` bits merge with those of `μ`,
uniformly in `k`; and the algorithmic prior merges with `μ` in total variation. -/
theorem Universal.ae_seqMeasure_mergesAlong (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure μ,
      MergesAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (μ x).toReal) z ∧
      Tendsto (fun n => condVariation (seqMeasure μ) (algPriorMeasure U) (z.take n))
        atTop (𝓝 0)
```

```lean
/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4) for an arbitrary lower
semicomputable measure `μ` and continuations of every length: there is a constant `K` such that
with probability at least `2^{-K}` under the algorithmic prior, its predictions for the next `k`
bits merge with those of `μ`, uniformly in `k`. -/
theorem Universal.algPriorMeasure_mergesAlong_ge (hU : Universal U) :
    ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, MergesAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z
```

```lean
theorem condWord_copyMachine (x y : List Bool) :
    condWord (fun x => (M copyMachine x).toReal) x y = 2⁻¹ ^ y.length
```

```lean
/-- A universal `M` learns the fair coin, for continuations of every length: on almost every
sequence of fair coin flips, the probability it predicts for each continuation `y` tends to
`2^{-|y|}`. -/
theorem Universal.ae_tendsto_cond_copy_word (hU : Universal U) :
    ∀ᵐ ω ∂tapeMeasure, ∀ y : List Bool,
      Tendsto (fun n => (cond U (ω.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length))
```


## `SOA/Solomonoff/Merging/Semimeasure.lean`

```lean
theorem (`ae_tendsto_condVariation`,
  `blockDist_cyl_le`).
* `δ(z₁…zₙ) / μ(z₁…zₙ)` is a nonnegative supermartingale under `P` whose expectation tends to
  `0`, so it tends to `0` almost surely (`ae_tendsto_div_prefixMass`); this bounds the
  difference between the predictions of `ν` and of `ν'` (`blockDist_le_add`).
```

```lean
/-- The predicted probability that the word `y` follows `x`. -/
noncomputable def condWord (ν : List Bool → ℝ) (x y : List Bool) : ℝ := ν (x ++ y) / ν x
```

```lean
/-- The `ℓ¹` distance between the predictions of `ν` and of `μ` for the next `k` bits after
`x`. -/
noncomputable def blockDist (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) : ℝ :=
  ∑ y ∈ wordsOfLength k, |condWord ν x y - condWord μ x y|
```

```lean
/-- The predictions of `ν` and `μ` merge along the sequence `z`: the `ℓ¹` distance between their
predictions for the next `k` bits after `z₁…zₙ` tends to `0` as `n → ∞`, uniformly in `k`. -/
def MergesAlong (ν μ : List Bool → ℝ) (z : Tape) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ k, blockDist ν μ (z.take n) k ≤ ε
```

```lean
theorem condWord_singleton (ν : List Bool → ℝ) (x : List Bool) (b : Bool) :
    condWord ν x [b] = condBit ν x b := rfl
```

```lean
theorem blockDist_nonneg (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) :
    0 ≤ blockDist ν μ x k
```

```lean
theorem blockDist_comm (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) :
    blockDist ν μ x k = blockDist μ ν x k
```

```lean
theorem abs_condWord_sub_le_blockDist (ν μ : List Bool → ℝ) (x y : List Bool) :
    |condWord ν x y - condWord μ x y| ≤ blockDist ν μ x y.length
```

```lean
/-- Merging gives convergence of the predicted probability of each fixed continuation. -/
theorem MergesAlong.tendsto_condWord_sub (h : MergesAlong ν μ z) (y : List Bool) :
    Tendsto (fun n => condWord ν (z.take n) y - condWord μ (z.take n) y) atTop (𝓝 0)
```

```lean
theorem sum_wordsOfLength_zero (f : List Bool → ℝ) : ∑ y ∈ wordsOfLength 0, f y = f []
```

```lean
/-- A superadditive function loses mass along continuations. -/
theorem sum_wordsOfLength_append_le {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ wordsOfLength k, f (x ++ y) ≤ f x
```

```lean
/-- An additive function keeps its mass along continuations. -/
theorem sum_wordsOfLength_append_eq {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) = f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ wordsOfLength k, f (x ++ y) = f x
```

```lean
/-- A sum over words of length `k + 1` is a sum over the first bit and words of length `k`. -/
theorem sum_wordsOfLength_succ_cons (g : List Bool → ℝ) (k : ℕ) :
    ∑ y ∈ wordsOfLength (k + 1), g y =
      ∑ w ∈ wordsOfLength k, (g (false :: w) + g (true :: w))
```

```lean
theorem condWord_measureReal_cyl (x y : List Bool) :
    condWord (fun x => P.real (cyl x)) x y = P[|cyl x].real (cyl (x ++ y))
```

```lean
theorem sum_cond_cyl_append (x : List Bool) {k : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ wordsOfLength k) :
    ∑ y ∈ S, P[|cyl x].real (cyl (x ++ y)) = P[|cyl x].real (⋃ y ∈ S, cyl (x ++ y))
```

```lean
theorem abs_sum_condWord_sub_le (x : List Bool) {k : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ wordsOfLength k) :
    |∑ y ∈ S, (condWord (fun x => P.real (cyl x)) x y -
      condWord (fun x => Q.real (cyl x)) x y)| ≤ condVariation P Q x
```

```lean
/-- The `ℓ¹` distance between the `k`-step predictions of two measures is at most twice the
total variation distance of their conditional distributions. -/
theorem blockDist_cyl_le (x : List Bool) (k : ℕ) :
    blockDist (fun x => P.real (cyl x)) (fun x => Q.real (cyl x)) x k ≤
      2 * condVariation P Q x
```

```lean
/-- **Merging of opinions for cylinder functions.** If `P ≪ Q`, then along `P`-almost every
sequence the predictions of `Q` for the next `k` bits merge with those of `P`, uniformly in
`k`. -/
theorem ae_mergesAlong_of_absolutelyContinuous (hPQ : P ≪ Q) :
    ∀ᵐ z ∂P, MergesAlong (fun x => Q.real (cyl x)) (fun x => P.real (cyl x)) z
```

```lean
/-- The largest measure below the semimeasure `ν`: `measurePart ν x` is the limit, as `k → ∞`,
of the mass that `ν` gives to the continuations of `x` by `k` bits. -/
noncomputable def measurePart (ν : List Bool → ℝ) (x : List Bool) : ℝ :=
  ⨅ k, ∑ y ∈ wordsOfLength k, ν (x ++ y)
```

```lean
theorem IsBitSemimeasure.antitone_sum_append (x : List Bool) :
    Antitone fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y)
```

```lean
theorem IsBitSemimeasure.bddBelow_sum_append (x : List Bool) :
    BddBelow (Set.range fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y))
```

```lean
theorem IsBitSemimeasure.tendsto_sum_append (x : List Bool) :
    Tendsto (fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y)) atTop (𝓝 (measurePart ν x))
```

```lean
theorem IsBitSemimeasure.measurePart_nonneg (x : List Bool) : 0 ≤ measurePart ν x
```

```lean
theorem IsBitSemimeasure.measurePart_le (x : List Bool) : measurePart ν x ≤ ν x
```

```lean
/-- The measure part is additive. -/
theorem IsBitSemimeasure.measurePart_additive (x : List Bool) :
    measurePart ν (x ++ [false]) + measurePart ν (x ++ [true]) = measurePart ν x
```

```lean
/-- A measure dominated by `ν` is dominated by the measure part of `ν`. -/
theorem le_measurePart {μ : List Bool → ℝ} (hμ : IsBitMeasure μ) {c : ℝ}
    (hdom : ∀ x, c * μ x ≤ ν x) (x : List Bool) : c * μ x ≤ measurePart ν x
```

```lean
/-- The total mass that `ν` leaks below the words of length `n` tends to `0`. -/
theorem IsBitSemimeasure.tendsto_sum_sub_measurePart :
    Tendsto (fun n => ∑ x ∈ wordsOfLength n, (ν x - measurePart ν x)) atTop (𝓝 0)
```

```lean
/-- A semimeasure gives the continuations of `x` by `k` bits total probability at most `1`. -/
theorem IsBitSemimeasure.sum_condWord_le_one {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (x : List Bool) (k : ℕ) : ∑ y ∈ wordsOfLength k, condWord ν x y ≤ 1
```

```lean
theorem prefixMass_eq (P : Measure Tape) (x : List Bool) : prefixMass P x = P.real (cyl x)
```

```lean
theorem div_mul_self_le {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : a / b * b ≤ a
```

```lean
/-- Let `δ ≥ 0` be superadditive with total mass on the words of length `n` tending to `0`.
Then `δ(z₁…zₙ) / P(z₁…zₙ)` (a nonnegative supermartingale under `P`) tends to `0` along
`P`-almost every sequence `z`. -/
theorem ae_tendsto_div_prefixMass (P : Measure Tape) [IsFiniteMeasure P] {δ : List Bool → ℝ}
    (h0 : ∀ x, 0 ≤ δ x) (hsub : ∀ x, δ (x ++ [false]) + δ (x ++ [true]) ≤ δ x)
    (hlim : Tendsto (fun n => ∑ x ∈ wordsOfLength n, δ x) atTop (𝓝 0)) :
    ∀ᵐ z ∂P, Tendsto (fun n => δ (z.take n) / prefixMass P (z.take n)) atTop (𝓝 0)
```

```lean
/-- The `k`-step predictions of `ν` and of an additive `ν' ≤ ν` differ in `ℓ¹` by at most twice
the fraction of the mass of `ν` at `x` that is missing from `ν'`. -/
theorem blockDist_le_add {ν ν' μ : List Bool → ℝ}
    (hadd : ∀ x, ν' (x ++ [false]) + ν' (x ++ [true]) = ν' x) (h0 : ∀ x, 0 ≤ ν' x)
    (hle : ∀ x, ν' x ≤ ν x) (hsup : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x)
    {x : List Bool} (hx : 0 < ν' x) (k : ℕ) :
    blockDist ν μ x k ≤ blockDist ν' μ x k + 2 * ((ν x - ν' x) / ν x)
```

```lean
theorem -/
```

```lean
/-- Along `P`-almost every sequence, a semimeasure that dominates `P` asymptotically leaks no
mass: the fraction of `ν(z₁…zₙ)` carried by the measure part of `ν` tends to `1`. This is
asymptotic normalisation over every horizon at once. -/
theorem ae_tendsto_measurePart_div :
    ∀ᵐ z ∂P, Tendsto (fun n => measurePart ν (z.take n) / ν (z.take n)) atTop (𝓝 1)
```

```lean
/-- **Asymptotic normalisation for every horizon** (the multi-step form of the second half of
Müller's Lemma 4.3). Along `P`-almost every sequence, the total probability that a dominating
semimeasure gives to the continuations by `k` bits tends to `1`, uniformly in `k`. (It is at
most `1` by `IsBitSemimeasure.sum_condWord_le_one`.) -/
theorem ae_eventually_sum_condWord_ge :
    ∀ᵐ z ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ wordsOfLength k, condWord ν (z.take n) y
```

```lean
/-- **Merging of multi-step predictions.** If the semimeasure `ν` dominates the probability
measure `P` on cylinders, then along `P`-almost every sequence the predictions of `ν` for the
next `k` bits merge with the true conditional probabilities, uniformly in `k`. -/
theorem ae_mergesAlong : ∀ᵐ z ∂P, MergesAlong ν (prefixMass P) z
```


## `SOA/Solomonoff/Muller.lean`

```lean
theorem
  (`SOA.Solomonoff.Levin`), so this loses no generality.
* His postulates use the *algorithmic prior* `P`, the Solomonoff normalisation of `M`. Here it is
  `algPrior U` as a function on strings, with its transition probabilities `normCond`, and as a
  measure on infinite sequences, `algPriorMeasure U` (`SOA.Solomonoff.Muller.PriorMeasure`).
```


## `SOA/Solomonoff/Muller/AlmostSure.lean`

```lean
/-- The predicted probability that the bit `b` follows `x`. -/
noncomputable def condBit (ν : List Bool → ℝ) (x : List Bool) (b : Bool) : ℝ :=
  ν (x ++ [b]) / ν x
```

```lean
/-- The normalised predicted probability that `b` follows `x`: the one-step prediction of the
Solomonoff normalisation of `ν`. -/
noncomputable def normCondBit (ν : List Bool → ℝ) (x : List Bool) (b : Bool) : ℝ :=
  ν (x ++ [b]) / (ν (x ++ [false]) + ν (x ++ [true]))
```

```lean
/-- The `μ`-expected squared difference of the two predictions of the bit `b` at step `t`. -/
noncomputable def expectedSqErrorBit (μ ν : List Bool → ℝ) (b : Bool) (t : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength t, μ x * (condBit μ x b - condBit ν x b) ^ 2
```

```lean
theorem expectedSqErrorBit_false (μ ν : List Bool → ℝ) (t : ℕ) :
    expectedSqErrorBit μ ν false t = expectedSqError μ ν t := rfl
```

```lean
theorem IsBitMeasure.comp_map_not (hμ : IsBitMeasure μ) : IsBitMeasure fun x => μ (x.map not) where
  nonneg _ := hμ.nonneg _
  nil := hμ.nil
  additive x
```

```lean
theorem IsBitSemimeasure.comp_map_not (hν : IsBitSemimeasure ν) :
    IsBitSemimeasure fun x => ν (x.map not) where
  nonneg _ := hν.nonneg _
  nil_le := hν.nil_le
  superadditive x
```

```lean
/-- Predicting `true` is predicting `false` after swapping the two bits. -/
theorem expectedSqErrorBit_true (μ ν : List Bool → ℝ) (t : ℕ) :
    expectedSqErrorBit μ ν true t =
      expectedSqError (fun x => μ (x.map not)) (fun x => ν (x.map not)) t
```

```lean
/-- **Solomonoff's convergence theorem for either bit**: the summed expected squared errors in
predicting `b` are at most `log (1/c) / 2`. -/
theorem sum_expectedSqErrorBit_le (hμ : IsBitMeasure μ) (hν : IsBitSemimeasure ν) {c : ℝ}
    (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) (b : Bool) (n : ℕ) :
    ∑ t ∈ Finset.range n, expectedSqErrorBit μ ν b t ≤ log (1 / c) / 2
```

```lean
theorem IsBitSemimeasure.append_singleton_le (hν : IsBitSemimeasure ν) (x : List Bool)
    (b : Bool) : ν (x ++ [b]) ≤ ν x
```

```lean
theorem IsBitSemimeasure.condBit_nonneg (hν : IsBitSemimeasure ν) (x : List Bool) (b : Bool) :
    0 ≤ condBit ν x b
```

```lean
theorem IsBitSemimeasure.condBit_le_one (hν : IsBitSemimeasure ν) (x : List Bool) (b : Bool) :
    condBit ν x b ≤ 1
```

```lean
theorem IsBitMeasure.condBit_false_add_true (hμ : IsBitMeasure μ) {x : List Bool}
    (hx : μ x ≠ 0) : condBit μ x false + condBit μ x true = 1
```

```lean
theorem normCondBit_eq_div {x : List Bool} (hx : ν x ≠ 0) (b : Bool) :
    normCondBit ν x b = condBit ν x b / (condBit ν x false + condBit ν x true)
```

```lean
/-- The probability that a `P`-random sequence begins with `x`. -/
noncomputable def prefixMass (P : Measure Tape) (x : List Bool) : ℝ :=
  P.real {ω | ω.take x.length = x}
```

```lean
theorem measurable_comp_take {β : Type*} [MeasurableSpace β] (G : List Bool → β) (t : ℕ) :
    Measurable fun ω : Tape => G (ω.take t) := fun S _ =>
  measurableSet_take_mem t (G ⁻¹' S)
```

```lean
/-- An integral of a function of the first `t` bits is a finite sum over words. -/
theorem lintegral_comp_take (t : ℕ) (G : List Bool → ℝ≥0∞) :
    ∫⁻ ω, G (ω.take t) ∂P = ∑ x ∈ wordsOfLength t, G x * P {ω | ω.take t = x}
```

```lean
theorem isBitMeasure_prefixMass : IsBitMeasure (prefixMass P) where
  nonneg _ := measureReal_nonneg
  nil
```

```lean
/-- The integrated squared error at step `t` is the expected squared error of
`SOA.Solomonoff.Convergence`. -/
theorem lintegral_sqError (ν : List Bool → ℝ) (b : Bool) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal
        ((condBit (prefixMass P) (ω.take t) b - condBit ν (ω.take t) b) ^ 2) ∂P =
      ENNReal.ofReal (expectedSqErrorBit (prefixMass P) ν b t)
```

```lean
/-- **Almost-sure convergence** (the first half of Müller's Lemma 4.3). If the semimeasure `ν`
dominates the probability measure `P` on cylinders, then along `P`-almost every sequence the
`ν`-prediction of each next bit approaches the true `P`-conditional probability. -/
theorem ae_tendsto_condBit_sub (b : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n => condBit ν (ω.take n) b - condBit (prefixMass P) (ω.take n) b)
      atTop (𝓝 0)
```

```lean
/-- Almost every sequence has only prefixes of positive probability. -/
theorem ae_forall_prefixMass_pos (P : Measure Tape) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ n, 0 < prefixMass P (ω.take n)
```

```lean
/-- **Asymptotic normalisation** (the second half of Müller's Lemma 4.3): along almost every
sequence a dominating semimeasure loses asymptotically no mass in its one-step predictions. -/
theorem ae_tendsto_sum_condBit :
    ∀ᵐ ω ∂P, Tendsto (fun n => condBit ν (ω.take n) false + condBit ν (ω.take n) true)
      atTop (𝓝 1)
```

```lean
/-- The normalised predictions of a dominating semimeasure converge too. -/
theorem ae_tendsto_normCondBit_sub :
    ∀ᵐ ω ∂P, ∀ b, Tendsto
      (fun n => normCondBit ν (ω.take n) b - condBit (prefixMass P) (ω.take n) b)
      atTop (𝓝 0)
```


## `SOA/Solomonoff/Muller/Emergence.lean`

```lean
/-- Outputs of the same length produced on one tape are equal. -/
theorem Produces.eq_of_length_eq {α : Type} [Primcodable α] {U : MonoMachine α} {x y : List α}
    {ω : Tape} (hx : ω ∈ Produces U x) (hy : ω ∈ Produces U y) (hl : x.length = y.length) :
    x = y
```

```lean
/-- The output stream of `T` on the tape `ω`: its `i`-th bit is the `i`-th bit that `T` ever
writes (and `false` if `T` writes at most `i` bits; see `MonoMachine.OutputsForever`). -/
noncomputable def MonoMachine.outSeq (T : MonoMachine Bool) (ω : Tape) : Tape := fun i =>
  if h : ∃ n, i < (T.run (ω.take n)).length then
    (T.run (ω.take (Nat.find h)))[i]'(Nat.find_spec h)
  else false
```

```lean
/-- The output of `T` on `ω` grows without bound. -/
def MonoMachine.OutputsForever (T : MonoMachine Bool) (ω : Tape) : Prop :=
  ∀ n, ∃ m, n ≤ (T.run (ω.take m)).length
```

```lean
theorem outSeq_eq_getElem (h : ω ∈ Produces T x) {i : ℕ} (hi : i < x.length) :
    T.outSeq ω i = x[i]
```

```lean
/-- Whatever `T` produces is a prefix of its output stream. -/
theorem take_outSeq_of_mem_produces (h : ω ∈ Produces T x) : (T.outSeq ω).take x.length = x
```

```lean
theorem exists_mem_produces_of_le {n m : ℕ} (h : n ≤ (T.run (ω.take m)).length) :
    ∃ x, x.length = n ∧ ω ∈ Produces T x
```

```lean
theorem MonoMachine.OutputsForever.exists_mem_produces (h : T.OutputsForever ω) (n : ℕ) :
    ∃ x, x.length = n ∧ ω ∈ Produces T x
```

```lean
/-- Conversely, a prefix of the output stream is produced, once the output is long enough. -/
theorem mem_produces_of_take_outSeq {m : ℕ} (hm : x.length ≤ (T.run (ω.take m)).length)
    (h : (T.outSeq ω).take x.length = x) : ω ∈ Produces T x
```

```lean
theorem measurable_outSeq (T : MonoMachine Bool) : Measurable T.outSeq
```

```lean
/-- The distribution of the output stream of `T` on a fair-coin tape. -/
noncomputable def MonoMachine.law (T : MonoMachine Bool) : Measure Tape :=
  tapeMeasure.map T.outSeq
```

```lean
/-- If `M T` is a measure, then `T` almost surely writes an infinite stream. -/
theorem ae_outputsForever (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ ω ∂tapeMeasure, T.OutputsForever ω
```

```lean
/-- The law of the output stream of a measure-computing machine has cylinder function `M T`. -/
theorem prefixMass_law (hT : IsBitMeasure fun x => (M T x).toReal) (x : List Bool) :
    prefixMass T.law x = (M T x).toReal
```

```lean
/-- A machine whose output grows without bound on *every* tape computes a measure. This is the
sure form of the requirement in Müller's Assumption 5.1 that the locator function "always yields
valid sequences of observer states". -/
theorem isBitMeasure_of_outputsForever (h : ∀ ω, T.OutputsForever ω) :
    IsBitMeasure fun x => (M T x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil
```

```lean
/-- The one-step predictions of `ν` and `μ` merge along the sequence `z`: for each bit `b`,
`ν(b | z₁…zₙ) - μ(b | z₁…zₙ) → 0`. As in Müller's Lemma 4.3, neither side need converge. -/
def PredictsAlong (ν μ : List Bool → ℝ) (z : Tape) : Prop :=
  ∀ b, Tendsto (fun n => condBit ν (z.take n) b - condBit μ (z.take n) b) atTop (𝓝 0)
```

```lean
/-- **Solomonoff induction** (Müller, Lemma 4.3), general form. If the semimeasure `ν` dominates
the measure `M T`, then along almost every output stream of `T` the predictions of `ν` merge
with the true conditional probabilities. -/
theorem ae_law_predictsAlong :
    ∀ᵐ z ∂T.law, PredictsAlong ν (fun x => (M T x).toReal) z
```

```lean
/-- **Asymptotic normalisation** (Müller, Lemma 4.3): along almost every output stream of `T`, a
dominating semimeasure asymptotically loses no mass in its one-step predictions. -/
theorem ae_law_tendsto_sum_condBit :
    ∀ᵐ z ∂T.law, Tendsto (fun n => condBit ν (z.take n) false + condBit ν (z.take n) true)
      atTop (𝓝 1)
```

```lean
/-- If `U` simulates `T` after `w`, then `M U` dominates `M T` with constant `2^{-|w|}`, as
real numbers. -/
theorem Simulates.toReal_dominates {w : List Bool} (hs : Simulates U T w) (x : List Bool) :
    (2⁻¹ : ℝ) ^ w.length * (M T x).toReal ≤ (M U x).toReal
```

```lean
/-- Solomonoff induction for a universal `M`: its predictions merge with those of every
machine-computed measure, along almost every stream of that measure. -/
theorem Universal.ae_law_predictsAlong_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- Asymptotic normalisation for a universal `M`. -/
theorem Universal.ae_law_tendsto_sum_condBit_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, Tendsto (fun n => condBit (fun x => (M U x).toReal) (z.take n) false +
      condBit (fun x => (M U x).toReal) (z.take n) true) atTop (𝓝 1)
```

```lean
/-- Solomonoff induction for the algorithmic prior `P` (the Solomonoff normalisation of a
universal `M`): the transition probabilities `P(b | z₁…zₙ)` merge with those of every
machine-computed measure, along almost every stream of that measure. -/
theorem Universal.ae_law_predictsAlong_algPrior (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- If `U` simulates `T` after `w`, then on a tape `w ++ ω` on which `T` writes forever, `U`
writes forever, and writes the same stream. -/
theorem Simulates.outSeq_prepend {w : List Bool} (hs : Simulates U T w)
    (hω : T.OutputsForever ω) :
    U.OutputsForever (Tape.prepend w ω) ∧ U.outSeq (Tape.prepend w ω) = T.outSeq ω
```

```lean
/-- **Asymptotic computability of statistics** (the analogue of Müller's Theorem 4.4 for the
fair-coin input measure). Let `U` simulate after the program `w` a machine `T` that computes a
measure, and let `ν` be a semimeasure dominating `M U`. Then there is an event of probability at
least `2^{-|w|}` on which `U` writes an infinite stream along which the predictions of `ν` merge
with those of the simple law `M T`. -/
theorem Simulates.exists_measurableSet_predictsAlong {w : List Bool} (hs : Simulates U T w)
    (hT : IsBitMeasure fun x => (M T x).toReal) {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (hM : ∀ x, (M U x).toReal ≤ ν x) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ tapeMeasure S ∧
      ∀ ω ∈ S, U.OutputsForever ω ∧
        PredictsAlong ν (fun x => (M T x).toReal) (U.outSeq ω)
```

```lean
/-- Theorem 4.4 for a universal machine, as a lower bound on the probability of the event that
`U` writes forever and the algorithmic prior's transition probabilities converge to those of
`M T`. The constant `K` is the length of a program making `U` emulate `T`. -/
theorem Universal.exists_measure_predictsAlong_ge (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ K : ℕ, 2⁻¹ ^ K ≤ tapeMeasure {ω | U.OutputsForever ω ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) (U.outSeq ω) ∧
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) (U.outSeq ω)}
```

```lean
/-- **Emergence of objective reality** (Müller, Theorem 5.2). Assumption 5.1 is made precise as
follows. Bob's third-person description, the computational process of Alice's world followed by
the locator function `f_B`, is a monotone machine `B` driven by fair coin flips whose output
(Bob's observer state) keeps growing: `M B` is a measure, which holds in particular if the
output grows on every tape (`isBitMeasure_of_outputsForever`). `P₃ʳᵈ` is `M B`, the law of
Bob's stream is `B.law`, and `P₁ˢᵗ` is the algorithmic prior `algPrior U` of a universal `U`.

Then with `P₃ʳᵈ`-probability one, `P₁ˢᵗ(b | z₁…zₙ) - P₃ʳᵈ(b | z₁…zₙ) → 0` for both bits `b`;
and the same holds for the unnormalised `M U` in place of the algorithmic prior. -/
theorem emergence_of_objective_reality {B : MonoMachine Bool} (hU : Universal U)
    (hB : IsBitMeasure fun x => (M B x).toReal) :
    ∀ᵐ z ∂B.law,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M B x).toReal) z ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (M B x).toReal) z
```

```lean
theorem outSeq_copyMachine (ω : Tape) : copyMachine.outSeq ω = ω
```

```lean
theorem law_copyMachine : copyMachine.law = tapeMeasure
```

```lean
theorem condBit_copyMachine (x : List Bool) (b : Bool) :
    condBit (fun x => (M copyMachine x).toReal) x b = 1 / 2
```

```lean
theorem condBit_toReal_M (U : MonoMachine Bool) (x : List Bool) (b : Bool) :
    condBit (fun x => (M U x).toReal) x b = (cond U x [b]).toReal
```

```lean
/-- A universal `M` learns the fair coin: on almost every sequence of fair coin flips, its
predicted probability for each value of the next bit tends to `1/2`. -/
theorem Universal.ae_tendsto_cond_copy (hU : Universal U) :
    ∀ᵐ ω ∂tapeMeasure, ∀ b,
      Tendsto (fun n => (cond U (ω.take n) [b]).toReal) atTop (𝓝 (1 / 2))
```


## `SOA/Solomonoff/Muller/Encoding.lean`

```lean
/-- A **structure-preserving map** of observer strings (Müller, Theorem 3.3): a computable
bijection of finite strings, with computable inverse, that preserves the prefix order. -/
structure Reencoding (α : Type) [Primcodable α] where
  /-- The underlying bijection of finite strings. -/
  toEquiv : List α ≃ List α
  /-- The prefix order ("earlier observer state") is preserved in both directions. -/
  prefix_iff' : ∀ x y, toEquiv x <+: toEquiv y ↔ x <+: y
  /-- The map is computable. -/
  computable : Computable toEquiv
  /-- The inverse map is computable. -/
  computable_symm : Computable toEquiv.symm
```

```lean
theorem prefix_iff {x y : List α} : φ x <+: φ y ↔ x <+: y := φ.prefix_iff' x y
```

```lean
/-- The inverse reencoding. -/
def symm : Reencoding α where
  toEquiv := φ.toEquiv.symm
  prefix_iff' x y := by
    rw [← φ.prefix_iff' (φ.toEquiv.symm x) (φ.toEquiv.symm y), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  computable := φ.computable_symm
  computable_symm := φ.computable
```

```lean
theorem symm_apply_apply (x : List α) : φ.symm (φ x) = x := φ.toEquiv.symm_apply_apply x
```

```lean
theorem apply_symm_apply (x : List α) : φ (φ.symm x) = x := φ.toEquiv.apply_symm_apply x
```

```lean
theorem symm_symm : φ.symm.symm = φ := rfl
```

```lean
theorem injective : Function.Injective φ := φ.toEquiv.injective
```

```lean
theorem map_nil : φ [] = []
```

```lean
theorem length_le (x : List α) : x.length ≤ (φ x).length
```

```lean
/-- A reencoding preserves length: the number of observations made so far. -/
theorem length_map (x : List α) : (φ x).length = x.length
```

```lean
/-- One more letter is one more letter after reencoding. -/
theorem exists_map_append_singleton (x : List α) (a : α) : ∃ b, φ (x ++ [a]) = φ x ++ [b]
```

```lean
/-- Müller's second defining property, `φ {x0, x1} = {φ(x)0, φ(x)1}`, over any alphabet. -/
theorem range_map_append_singleton (x : List α) :
    Set.range (fun a => φ (x ++ [a])) = Set.range fun a => φ x ++ [a]
```

```lean
/-- A bijection of strings with Müller's two properties, `φ ε = ε` (which follows) and
`φ {xa | a} = {φ(x)a | a}`, preserves the prefix order, so it is a `Reencoding` once it and its
inverse are computable. -/
def ofChildren (e : List α ≃ List α)
    (he : ∀ x, Set.range (fun a => e (x ++ [a])) = Set.range fun a => e x ++ [a])
    (hc : Computable e) (hc' : Computable e.symm) : Reencoding α where
  toEquiv := e
  computable := hc
  computable_symm := hc'
  prefix_iff' x y := by
    have mono : ∀ (g : List α → List α),
        (∀ x a, ∃ b, g (x ++ [a]) = g x ++ [b]) → ∀ x y, x <+: y → g x <+: g y := by
      rintro g hg x _ ⟨t, rfl⟩
      induction t using List.reverseRecOn with
      | nil => rw [List.append_nil]
      | append_singleton t a ih =>
        obtain ⟨b, hb⟩ := hg (x ++ t) a
        rw [← List.append_assoc, hb]
        exact ih.trans (List.prefix_append _ _)
    have h₁ : ∀ x a, ∃ b, e (x ++ [a]) = e x ++ [b] := fun x a => by
      obtain ⟨b, hb⟩ := (he x).subset ⟨a, rfl⟩
      exact ⟨b, hb.symm⟩
    have h₂ : ∀ z b, ∃ a, e.symm (z ++ [b]) = e.symm z ++ [a] := fun z b => by
      obtain ⟨a, ha⟩ : e (e.symm z) ++ [b] ∈ Set.range fun a => e (e.symm z ++ [a]) :=
        (he (e.symm z)).symm.subset ⟨b, rfl⟩
      rw [Equiv.apply_symm_apply] at ha
      exact ⟨a, by rw [← ha, Equiv.symm_apply_apply]⟩
    refine ⟨fun h => ?_, mono e h₁ x y⟩
    simpa using mono e.symm h₂ _ _ h
```

```lean
/-- The letterwise reencoding: a computable permutation of the alphabet applied to every
letter. -/
def ofLetter (e : α ≃ α) (he : Computable e) (he' : Computable e.symm) : Reencoding α where
  toEquiv := Equiv.listEquivOfEquiv e
  computable := computable_list_map he
  computable_symm := computable_list_map he'
  prefix_iff' x y := by
    refine ⟨fun h => ?_, fun h => h.map e⟩
    have := h.map e.symm
    simpa [Equiv.listEquivOfEquiv] using this
```

```lean
theorem ofLetter_apply (e : α ≃ α) (he : Computable e) (he' : Computable e.symm)
    (x : List α) : ofLetter e he he' x = x.map e := rfl
```

```lean
/-- Müller's example: bitwise inversion. -/
def bitFlip : Reencoding Bool :=
  ofLetter Equiv.boolNot Primrec.not.to_comp Primrec.not.to_comp
```

```lean
/-- The machine `φ ∘ U`: run `U` and reencode its output. Müller's `φ⁻¹ ∘ U` is
`U.reencode φ.symm`. -/
def MonoMachine.reencode (φ : Reencoding α) (U : MonoMachine α) : MonoMachine α where
  run p := φ (U.run p)
  mono p q h := φ.prefix_iff.2 (U.mono p q h)
  comp := φ.computable.comp U.comp
```

```lean
theorem prefix_reencode_iff (U : MonoMachine α) (h : List α) (p : List Bool) :
    h <+: (U.reencode φ).run p ↔ φ.symm h <+: U.run p
```

```lean
theorem produces_reencode (U : MonoMachine α) (h : List α) :
    Produces (U.reencode φ) h = Produces U (φ.symm h)
```

```lean
/-- `M` transforms covariantly under reencoding: `M_{φ ∘ U}(h) = M_U(φ⁻¹ h)`. -/
theorem M_reencode (U : MonoMachine α) (h : List α) :
    M (U.reencode φ) h = M U (φ.symm h)
```

```lean
/-- Müller's form: `M_{φ⁻¹ ∘ U} = M_U ∘ φ`. -/
theorem M_reencode_symm (U : MonoMachine α) (h : List α) :
    M (U.reencode φ.symm) h = M U (φ h)
```

```lean
theorem Simulates.reencode {U T : MonoMachine α} {c : List Bool} (hs : Simulates U T c) :
    Simulates (U.reencode φ) (T.reencode φ) c := fun ω h => by
  simp only [prefix_reencode_iff]
  exact hs ω (φ.symm h)
```

```lean
theorem reencode_reencode_symm_run (U : MonoMachine α) (p : List Bool) :
    ((U.reencode φ.symm).reencode φ).run p = U.run p
```

```lean
/-- **Encoding invariance of universality.** Reencoding the output of a universal machine gives
a universal machine. -/
theorem Universal.reencode {U : MonoMachine α} (hU : Universal U) : Universal (U.reencode φ)
```

```lean
/-- **Encoding invariance** for `M` (Müller, Theorem 3.3 with `M` in place of its
normalisation): the set of universal semimeasures is invariant under every structure-preserving
map of observer strings. -/
theorem image_M_universal_eq :
    (fun U : MonoMachine α => M U) '' {U | Universal U} =
      (fun U : MonoMachine α => M U ∘ φ) '' {U | Universal U}
```

```lean
theorem sum_M_map_append_singleton (U : MonoMachine α) (x : List α) :
    ∑ b, M U (φ (x ++ [b])) = ∑ b, M U (φ x ++ [b])
```

```lean
/-- The algorithmic prior transforms like `M`: `P_{φ⁻¹ ∘ U} = P_U ∘ φ` (the first line of
Müller's proof of Theorem 3.3). -/
theorem algPrior_reencode_symm (U : MonoMachine α) (x : List α) :
    algPrior (U.reencode φ.symm) x = algPrior U (φ x)
```

```lean
theorem algPrior_reencode (U : MonoMachine α) (x : List α) :
    algPrior (U.reencode φ) x = algPrior U (φ.symm x)
```

```lean
/-- **Encoding invariance** (Müller, Theorem 3.3): the set of algorithmic priors is invariant
under every structure-preserving map, `{P_U | U universal} = {P_U ∘ φ | U universal}`. -/
theorem image_algPrior_universal_eq :
    (fun U : MonoMachine α => algPrior U) '' {U | Universal U} =
      (fun U : MonoMachine α => algPrior U ∘ φ) '' {U | Universal U}
```

```lean
/-- The letterwise case: mapping a computable permutation of the alphabet over the output of a
universal machine gives a universal machine. -/
theorem Universal.map_equiv {U : MonoMachine α} (hU : Universal U) (e : α ≃ α)
    (he : Computable e) (he' : Computable e.symm) : Universal (U.map e he)
```


## `SOA/Solomonoff/Muller/Persistence.lean`

```lean
theorem is proved for every bit semimeasure `ν` that is bounded below by a positive
constant along the canonical passing path of `f` (`sum_one_sub_passCond_le`), with the explicit
bound `log (1/c)` that Müller states after the theorem. It applies to every semimeasure that
dominates `M U` for a universal `U` (`Universal.sum_one_sub_passCond_le`), in particular to
`M U` itself and to its Solomonoff normalisation `algPrior U`, which is Müller's `P`.
```

```lean
/-- A **sustainable computable test** (Müller, Definition 4.1): a computable yes/no property of
finite bit strings that holds of the empty string and, whenever it holds, can still hold after
one more bit. -/
structure IsSustainableTest (f : List Bool → Bool) : Prop where
  /-- The test is computable. -/
  computable : Computable f
  /-- The empty observer state passes. -/
  nil : f [] = true
  /-- A state that passes has a one-bit continuation that passes. -/
  extend : ∀ x, f x = true → ∃ a, f (x ++ [a]) = true
```

```lean
/-- The test `f` has held at every moment of the history `x`: on every prefix of `x`. -/
def Passes (f : List Bool → Bool) (x : List Bool) : Prop := ∀ y ∈ x.inits, f y = true
```

```lean
theorem passes_iff {x : List Bool} : Passes f x ↔ ∀ y, y <+: x → f y = true
```

```lean
theorem passes_nil : Passes f [] ↔ f [] = true
```

```lean
theorem passes_append_singleton {x : List Bool} {a : Bool} :
    Passes f (x ++ [a]) ↔ Passes f x ∧ f (x ++ [a]) = true
```

```lean
/-- The canonical passing path of a test: extend by `true` if that passes, else by `false`. -/
def testPath (f : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => testPath f n ++ [f (testPath f n ++ [true])]
```

```lean
theorem length_testPath (f : List Bool → Bool) (n : ℕ) : (testPath f n).length = n
```

```lean
theorem testPath_prefix (f : List Bool → Bool) {m n : ℕ} (h : m ≤ n) :
    testPath f m <+: testPath f n
```

```lean
theorem IsSustainableTest.passes_testPath (hf : IsSustainableTest f) (n : ℕ) :
    Passes f (testPath f n)
```

```lean
theorem computable_testPath (hf : Computable f) : Computable (testPath f)
```

```lean
/-- The machine that prints the canonical passing path of `f`, one bit per input bit read. -/
def testMachine (f : List Bool → Bool) (hf : Computable f) : MonoMachine Bool where
  run p := testPath f p.length
  mono _ _ h := testPath_prefix f h.length_le
  comp := (computable_testPath hf).comp Computable.list_length
```

```lean
theorem M_testMachine (hf : Computable f) (n : ℕ) : M (testMachine f hf) (testPath f n) = 1
```

```lean
/-- The `ν`-mass of the histories of length `n` on which `f` has always held (Müller's
`p(1ⁿ)`). -/
noncomputable def passMass (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength n with Passes f x, ν x
```

```lean
/-- The `ν`-mass of the histories of length `n + 1` on which `f` held up to time `n` and fails
at time `n + 1` (Müller's `p(1ⁿ0)`). -/
noncomputable def failMass (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength (n + 1) with Passes f x.dropLast ∧ f x = false, ν x
```

```lean
/-- The probability that `f` holds at time `n + 1` given that it has held up to time `n`
(Müller's `p(1 | 1ⁿ)`). -/
noncomputable def passCond (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  passMass ν f (n + 1) / passMass ν f n
```

```lean
/-- The probability that `f` fails at time `n + 1` given that it has held up to time `n`
(Müller's `p(0 | 1ⁿ)`). -/
noncomputable def failCond (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  failMass ν f n / passMass ν f n
```

```lean
theorem passMass_zero (hf : f [] = true) : passMass ν f 0 = ν []
```

```lean
theorem failMass_nonneg (hν : IsBitSemimeasure ν) (n : ℕ) : 0 ≤ failMass ν f n
```

```lean
/-- Passing and failing next are disjoint continuations of having passed so far. -/
theorem passMass_succ_add_failMass_le (hν : IsBitSemimeasure ν) (n : ℕ) :
    passMass ν f (n + 1) + failMass ν f n ≤ passMass ν f n
```

```lean
theorem IsSustainableTest.le_passMass (hf : IsSustainableTest f) (hν : IsBitSemimeasure ν)
    (n : ℕ) : ν (testPath f n) ≤ passMass ν f n
```

```lean
/-- If a positive sequence stays above `c > 0` and starts at most at `1`, its successive ratios
are close to `1` in total: `∑ (1 - q (n + 1) / q n) ≤ log (1 / c)`. -/
theorem sum_one_sub_div_le {q : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ n, c ≤ q n) (h0 : q 0 ≤ 1)
    (N : ℕ) : ∑ n ∈ Finset.range N, (1 - q (n + 1) / q n) ≤ log (1 / c)
```

```lean
theorem passMass_pos (n : ℕ) : 0 < passMass ν f n
```

```lean
/-- A semimeasure may lose mass, so failing next is at most not passing next. -/
theorem failCond_le (n : ℕ) : failCond ν f n ≤ 1 - passCond ν f n
```

```lean
theorem failCond_nonneg (n : ℕ) : 0 ≤ failCond ν f n
```

```lean
theorem passCond_le_one (n : ℕ) : passCond ν f n ≤ 1
```

```lean
/-- **Persistence of regularities** for a semimeasure `ν` with `ν ≥ c > 0` along the canonical
passing path of a sustainable test: the conditional probabilities of the test continuing to
pass are close to `1` in total, with budget `log (1 / c)`. -/
theorem sum_one_sub_passCond_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - passCond ν f n) ≤ log (1 / c)
```

```lean
/-- The conditional probabilities of a first failure sum to at most `log (1 / c)`. -/
theorem sum_failCond_le (N : ℕ) : ∑ n ∈ Finset.range N, failCond ν f n ≤ log (1 / c)
```

```lean
theorem summable_one_sub_passCond : Summable fun n => 1 - passCond ν f n
```

```lean
theorem summable_failCond : Summable (failCond ν f)
```

```lean
theorem tendsto_passCond : Tendsto (passCond ν f) atTop (𝓝 1)
```

```lean
theorem toReal_M_le_one (U : MonoMachine Bool) (x : List Bool) : (M U x).toReal ≤ 1
```

```lean
/-- Simulating the test machine after `w` bounds `M U` below by `2^{-|w|}` on the passing
path. -/
theorem Simulates.le_toReal_M_testPath {U : MonoMachine Bool} {w : List Bool}
    (hf : Computable f) (hs : Simulates U (testMachine f hf) w) (n : ℕ) :
    (2⁻¹ : ℝ) ^ w.length ≤ (M U (testPath f n)).toReal
```

```lean
/-- **Persistence of regularities** (Müller, Theorem 4.2, with the bound he states after it).
Let `ν` be a semimeasure dominating `M U` for a universal `U`: `M U` itself, or its Solomonoff
normalisation. For a sustainable computable test `f` there is a constant `K`, the length of a
program making `U` print a passing path, such that the conditional probabilities that `f`
keeps holding miss `1` by at most `K log 2` in total. -/
theorem Universal.sum_one_sub_passCond_le :
    ∃ K : ℕ, ∀ N, ∑ n ∈ Finset.range N, (1 - passCond ν f n) ≤ K * log 2 ∧
      ∑ n ∈ Finset.range N, failCond ν f n ≤ K * log 2
```

```lean
/-- **Persistence of regularities**: `p(1 | 1ⁿ) → 1`. -/
theorem Universal.tendsto_passCond : Tendsto (passCond ν f) atTop (𝓝 1)
```

```lean
/-- **Persistence of regularities**: `∑ₙ p(0 | 1ⁿ) < ∞`. -/
theorem Universal.summable_failCond : Summable (failCond ν f)
```

```lean
/-- The Solomonoff normalisation of `M U` is a bit semimeasure. -/
theorem isBitSemimeasure_algPrior (U : MonoMachine Bool) :
    IsBitSemimeasure fun x => (algPrior U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le
```

```lean
theorem toReal_M_le_algPrior (U : MonoMachine Bool) (x : List Bool) :
    (M U x).toReal ≤ (algPrior U x).toReal
```

```lean
/-- Theorem 4.2 for `M U` itself. -/
theorem Universal.tendsto_passCond_M {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) :
    Tendsto (passCond (fun x => (M U x).toReal) f) atTop (𝓝 1)
```

```lean
/-- Theorem 4.2 for the algorithmic prior `P`, the Solomonoff normalisation of `M U`: this is
Müller's statement. -/
theorem Universal.tendsto_passCond_algPrior {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) :
    Tendsto (passCond (fun x => (algPrior U x).toReal) f) atTop (𝓝 1)
```

```lean
theorem Universal.summable_failCond_algPrior {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) : Summable (failCond (fun x => (algPrior U x).toReal) f)
```

```lean
/-- The test "every bit so far is `1`". -/
def allTrue (x : List Bool) : Bool := x.all id
```

```lean
theorem allTrue_eq_true_iff {x : List Bool} :
    allTrue x = true ↔ x = List.replicate x.length true
```

```lean
theorem isSustainableTest_allTrue : IsSustainableTest allTrue where
  computable := (Primrec.list_all Primrec.id Primrec.snd.to₂).to_comp
  nil := rfl
  extend x hx := ⟨true, by
    simp only [allTrue, List.all_eq_true, id_eq, List.mem_append, List.mem_singleton] at hx ⊢
    rintro b (hb | rfl)
    · exact hx b hb
    · rfl⟩
```

```lean
theorem passes_allTrue_iff {x : List Bool} :
    Passes allTrue x ↔ x = List.replicate x.length true
```

```lean
theorem passMass_allTrue (ν : List Bool → ℝ) (n : ℕ) :
    passMass ν allTrue n = ν (List.replicate n true)
```

```lean
theorem failMass_allTrue (ν : List Bool → ℝ) (n : ℕ) :
    failMass ν allTrue n = ν (List.replicate n true ++ [false])
```

```lean
theorem cond_le_one {α : Type} [Primcodable α] (U : MonoMachine α) (h h' : List α) :
    cond U h h' ≤ 1
```

```lean
theorem passCond_M_allTrue (U : MonoMachine Bool) (n : ℕ) :
    passCond (fun x => (M U x).toReal) allTrue n =
      (cond U (List.replicate n true) [true]).toReal
```

```lean
theorem failCond_M_allTrue (U : MonoMachine Bool) (n : ℕ) :
    failCond (fun x => (M U x).toReal) allTrue n =
      (cond U (List.replicate n true) [false]).toReal
```

```lean
/-- After the observations `1ⁿ`, a universal `M` predicts another `1` with probability tending
to `1`. -/
theorem Universal.tendsto_cond_replicate_true {U : MonoMachine Bool} (hU : Universal U) :
    Tendsto (fun n => cond U (List.replicate n true) [true]) atTop (𝓝 1)
```

```lean
/-- The `M`-probabilities of a `0` after `1ⁿ` are summable, with total at most `K log 2` for the
length `K` of a program making `U` print `1 1 1 …`. -/
theorem Universal.tsum_cond_replicate_false_le {U : MonoMachine Bool} (hU : Universal U) :
    ∃ K : ℕ, ∑' n, cond U (List.replicate n true) [false] ≤ ENNReal.ofReal (K * log 2)
```

```lean
theorem Universal.tsum_cond_replicate_false_ne_top {U : MonoMachine Bool} (hU : Universal U) :
    ∑' n, cond U (List.replicate n true) [false] ≠ ⊤
```


## `SOA/Solomonoff/Muller/Prior.lean`

```lean
/-- A universal machine gives every finite string positive probability. -/
theorem Universal.M_pos {U : MonoMachine α} (hU : Universal U) (h : List α) : 0 < M U h
```

```lean
theorem M_ne_top (U : MonoMachine α) (h : List α) : M U h ≠ ⊤
```

```lean
/-- The one-step transition probability of the Solomonoff normalisation:
`P(a | x) = M(xa) / ∑_b M(xb)`. -/
noncomputable def normCond (U : MonoMachine α) (x : List α) (a : α) : ℝ≥0∞ :=
  M U (x ++ [a]) / ∑ b, M U (x ++ [b])
```

```lean
noncomputable def algPriorRev (U : MonoMachine α) : List α → ℝ≥0∞
  | [] => 1
  | a :: r => algPriorRev U r * normCond U r.reverse a
```

```lean
/-- The **Solomonoff normalisation** of `M U` (Müller's *algorithmic prior* `P`):
`P(ε) = 1` and `P(xa) = P(x) · M(xa) / ∑_b M(xb)`; see `algPrior_nil` and
`algPrior_append_singleton`. -/
noncomputable def algPrior (U : MonoMachine α) (x : List α) : ℝ≥0∞ := algPriorRev U x.reverse
```

```lean
theorem algPrior_nil (U : MonoMachine α) : algPrior U [] = 1 := rfl
```

```lean
theorem algPrior_append_singleton (U : MonoMachine α) (x : List α) (a : α) :
    algPrior U (x ++ [a]) = algPrior U x * normCond U x a
```

```lean
theorem sum_M_append_singleton_ne_top (U : MonoMachine α) (x : List α) :
    ∑ b, M U (x ++ [b]) ≠ ⊤
```

```lean
theorem sum_normCond_le_one (U : MonoMachine α) (x : List α) : ∑ a, normCond U x a ≤ 1
```

```lean
theorem sum_normCond (U : MonoMachine α) (x : List α) (h : ∑ b, M U (x ++ [b]) ≠ 0) :
    ∑ a, normCond U x a = 1
```

```lean
theorem normCond_le_one (U : MonoMachine α) (x : List α) (a : α) : normCond U x a ≤ 1
```

```lean
/-- `M(a | x) ≤ P(a | x)`: normalising only raises the one-step predictions. -/
theorem cond_singleton_le_normCond (U : MonoMachine α) (x : List α) (a : α) :
    cond U x [a] ≤ normCond U x a
```

```lean
/-- `M(x) ≤ P(x)`: the algorithmic prior dominates the semimeasure it normalises. -/
theorem M_le_algPrior (U : MonoMachine α) (x : List α) : M U x ≤ algPrior U x
```

```lean
/-- The algorithmic prior is a semimeasure. -/
theorem sum_algPrior_append_singleton_le (U : MonoMachine α) (x : List α) :
    ∑ a, algPrior U (x ++ [a]) ≤ algPrior U x
```

```lean
theorem algPrior_append_singleton_le (U : MonoMachine α) (x : List α) (a : α) :
    algPrior U (x ++ [a]) ≤ algPrior U x
```

```lean
theorem algPrior_le_one (U : MonoMachine α) (x : List α) : algPrior U x ≤ 1
```

```lean
/-- For a universal machine over a nonempty alphabet the algorithmic prior is additive: it is a
probability measure on cylinders. -/
theorem Universal.sum_algPrior_append_singleton [Nonempty α] {U : MonoMachine α}
    (hU : Universal U) (x : List α) : ∑ a, algPrior U (x ++ [a]) = algPrior U x
```


## `SOA/Solomonoff/Muller/PriorMeasure.lean`

```lean
theorem (`SOA.Solomonoff.Levin`), every lower semicomputable measure is `M T` for a
  machine `T`, so Theorems 4.4 and 5.2 hold for every such measure, with no machine in the
  statement. A measure whose values can be computed to any precision (`ComputableApprox`,
  Müller's notion of a computable measure) is lower semicomputable
  (`ComputableApprox.lowerSemicomputable`).
```

```lean
/-- The **algorithmic prior** of `U` as a measure on infinite bit sequences: the measure with
cylinder function `algPrior U` (for universal `U`, `Universal.algPriorMeasure_cyl`). -/
noncomputable def algPriorMeasure (U : MonoMachine Bool) : Measure Tape := seqMeasure (algPrior U)
```

```lean
theorem Universal.algPrior_additive (hU : Universal U) (x : List Bool) :
    algPrior U (x ++ [false]) + algPrior U (x ++ [true]) = algPrior U x
```

```lean
theorem Universal.algPriorMeasure_cyl (hU : Universal U) (x : List Bool) :
    algPriorMeasure U (cyl x) = algPrior U x
```

```lean
/-- The output law of a measure-computing machine has cylinder function `M T`. -/
theorem law_cyl (hT : IsBitMeasure fun x => (M T x).toReal) (x : List Bool) :
    T.law (cyl x) = M T x
```

```lean
theorem law_eq_seqMeasure (hT : IsBitMeasure fun x => (M T x).toReal) :
    T.law = seqMeasure (M T)
```

```lean
/-- The algorithmic prior dominates the output law of every machine that `U` simulates, as
measures: `P ≥ 2^{-|w|} μ` on all events, not only on cylinders. -/
theorem Simulates.smul_law_le_algPriorMeasure {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    (2⁻¹ ^ w.length : ℝ≥0∞) • T.law ≤ algPriorMeasure U
```

```lean
/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4). Let `U` be universal and
simulate after the program `w` a machine `T` that computes a measure. Then with probability at
least `2^{-|w|}` under the algorithmic prior `P` of `U`, the transition probabilities of `P`
(and those of `M U`) merge with those of `M T` along the sequence. -/
theorem Simulates.algPriorMeasure_predictsAlong_ge {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z ∧
        PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z
```

```lean
/-- **Every lower semicomputable measure is the output law of a monotone machine** fed with fair
coin flips (Levin's theorem for measures). -/
theorem exists_monoMachine_law_eq_seqMeasure :
    ∃ T : MonoMachine Bool, M T = μ ∧ IsBitMeasure (fun x => (M T x).toReal) ∧
      T.law = seqMeasure μ
```

```lean
/-- **Solomonoff induction and emergence of objective reality** (Müller, Lemma 4.3 and
Theorem 5.2) for an arbitrary lower semicomputable measure `μ`: with `μ`-probability one, the
transition probabilities of the algorithmic prior of a universal machine, and those of its
semimeasure `M U`, merge with those of `μ`. -/
theorem Universal.ae_seqMeasure_predictsAlong (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure μ,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (μ x).toReal) z
```

```lean
/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4) for an arbitrary lower
semicomputable measure `μ`: there is a constant `K`, the length of a program making `U` emulate
a machine for `μ`, such that with probability at least `2^{-K}` under the algorithmic prior, its
transition probabilities converge to those of `μ`. -/
theorem Universal.algPriorMeasure_predictsAlong_ge (hU : Universal U) :
    ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z
```

```lean
/-- `f` is **computable** in the sense Müller uses for measures (*Law without law*, §2 and
§3.3): a program computes, from the argument and `n`, a dyadic approximation `g / 2ⁿ` with
`|f - g / 2ⁿ| ≤ 2⁻ⁿ`. -/
def ComputableApprox {β : Type} [Primcodable β] (f : β → ℝ≥0∞) : Prop :=
  ∃ g : β → ℕ → ℕ, Computable₂ g ∧
    ∀ b n, (g b n : ℝ≥0∞) * 2⁻¹ ^ n ≤ f b + 2⁻¹ ^ n ∧ f b ≤ ((g b n : ℝ≥0∞) + 1) * 2⁻¹ ^ n
```

```lean
/-- Numerators over `2ⁿ` of the running maximum of the lower estimates `(g n - 1) / 2ⁿ`. -/
def lowerNum (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0 - 1
  | n + 1 => max (2 * lowerNum g n) (g (n + 1) - 1)
```

```lean
theorem pred_le_lowerNum (g : ℕ → ℕ) (n : ℕ) : g n - 1 ≤ lowerNum g n
```

```lean
theorem pred_mul_le (n : ℕ) : ((g n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n ≤ v
```

```lean
theorem lowerNum_mul_le (n : ℕ) : (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n ≤ v
```

```lean
theorem monotone_lowerNum_mul (g : ℕ → ℕ) :
    Monotone fun n => (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n
```

```lean
theorem le_iSup_lowerNum_mul : v ≤ ⨆ n, (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n
```

```lean
/-- A computable function is lower semicomputable. -/
theorem ComputableApprox.lowerSemicomputable {β : Type} [Primcodable β] {f : β → ℝ≥0∞}
    (hf : ComputableApprox f) : LowerSemicomputable f
```

```lean
/-- **Every computable measure is the semimeasure of a monotone machine**, and the output law
of that machine is the measure. -/
theorem ComputableApprox.exists_monoMachine {μ : List Bool → ℝ≥0∞} (hμ : ComputableApprox μ)
    (hnil : μ [] = 1) (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) :
    ∃ T : MonoMachine Bool, M T = μ ∧ T.law = seqMeasure μ
```

```lean
theorem then
says that a universal prior learns fair coin flips. -/
```


## `SOA/Solomonoff/Muller/SeqMeasure.lean`

```lean
theorem for the Cantor space; here it is obtained
from Mathlib's infinite product measure without a separate extension argument.
```

```lean
/-- The cylinder of `x`: the infinite sequences that begin with `x`. -/
def cyl (x : List Bool) : Set Tape := {ω | ω.take x.length = x}
```

```lean
theorem measurableSet_cyl (x : List Bool) : MeasurableSet (cyl x) := measurableSet_take_eq _ _
```

```lean
theorem cyl_nil : cyl [] = Set.univ
```

```lean
theorem mem_cyl_append_singleton {ω : Tape} {x : List Bool} {b : Bool} :
    ω ∈ cyl (x ++ [b]) ↔ ω ∈ cyl x ∧ ω x.length = b
```

```lean
/-- Every measure is additive on cylinders. -/
theorem measure_cyl_add (P : Measure Tape) (x : List Bool) :
    P (cyl (x ++ [false])) + P (cyl (x ++ [true])) = P (cyl x)
```

```lean
theorem isPiSystem_range_cyl : IsPiSystem (Set.range cyl)
```

```lean
theorem generateFrom_range_cyl :
    MeasurableSpace.generateFrom (Set.range cyl) = (inferInstance : MeasurableSpace Tape)
```

```lean
/-- Finite measures on bit sequences that agree on all cylinders are equal. -/
theorem measure_ext_of_cyl {P Q : Measure Tape} [IsFiniteMeasure P]
    (h : ∀ x, P (cyl x) = Q (cyl x)) : P = Q
```

```lean
/-- The distribution of a bit that is `false` with probability `min c 1`. -/
noncomputable def bitDist (c : ℝ≥0∞) : Measure Bool :=
  min c 1 • Measure.dirac false + (1 - min c 1) • Measure.dirac true
```

```lean
theorem bitDist_false (c : ℝ≥0∞) : bitDist c {false} = min c 1
```

```lean
theorem bitDist_true (c : ℝ≥0∞) : bitDist c {true} = 1 - min c 1
```

```lean
/-- The conditional probabilities of an additive function multiply back to it. -/
theorem bitDist_mul {μ : List Bool → ℝ≥0∞} {y : List Bool} (hy : μ y ≠ ⊤)
    (hadd : μ (y ++ [false]) + μ (y ++ [true]) = μ y) (b : Bool) :
    bitDist (μ (y ++ [false]) / μ y) {b} * μ y = μ (y ++ [b])
```

```lean
/-- Independent bits, one for each finite string `z`: the bit at `z` is `false` with the
conditional probability `μ (z ++ [false]) / μ z`. -/
noncomputable def treeMeasure : Measure (List Bool → Bool) :=
  Measure.infinitePi fun z => bitDist (μ (z ++ [false]) / μ z)
```

```lean
/-- The first `n` bits of the path selected by the bits `u`. -/
def pathPrefix (u : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => pathPrefix u n ++ [u (pathPrefix u n)]
```

```lean
/-- The path selected by the bits `u`: after the history `z`, the next bit is `u z`. -/
def path (u : List Bool → Bool) : Tape := fun n => u (pathPrefix u n)
```

```lean
theorem take_path (u : List Bool → Bool) (n : ℕ) : (path u).take n = pathPrefix u n
```

```lean
/-- The event that the selected path begins with `x`. -/
def pathCyl (x : List Bool) : Set (List Bool → Bool) := path ⁻¹' cyl x
```

```lean
theorem mem_pathCyl_append_singleton {u : List Bool → Bool} {x : List Bool} {b : Bool} :
    u ∈ pathCyl (x ++ [b]) ↔ u ∈ pathCyl x ∧ u x = b
```

```lean
/-- The event that the path begins with `x` is a finite box, and its probability is
`μ x / μ []`. -/
theorem exists_box (hfin : ∀ x, μ x ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    ∃ (s : Finset (List Bool)) (t : List Bool → Set Bool),
      (∀ z ∈ s, z.length < x.length) ∧ pathCyl x = (s : Set (List Bool)).pi t ∧
        μ [] * ∏ z ∈ s, bitDist (μ (z ++ [false]) / μ z) (t z) = μ x
```

```lean
theorem measurableSet_pathCyl (x : List Bool) : MeasurableSet (pathCyl x)
```

```lean
theorem measurable_path : Measurable path
```

```lean
theorem measure_pathCyl (hfin : ∀ x, μ x ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    μ [] * treeMeasure μ (pathCyl x) = μ x
```

```lean
/-- The measure on infinite bit sequences with cylinder function `μ` (`seqMeasure_cyl`), for an
additive `μ` with `μ []` finite. -/
noncomputable def seqMeasure : Measure Tape := μ [] • (treeMeasure μ).map path
```

```lean
/-- **Extension.** The cylinder function of `seqMeasure μ` is `μ`. -/
theorem seqMeasure_cyl (hnil : μ [] ≠ ⊤)
    (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) (x : List Bool) :
    seqMeasure μ (cyl x) = μ x
```

```lean
theorem isFiniteMeasure_seqMeasure (hnil : μ [] ≠ ⊤) : IsFiniteMeasure (seqMeasure μ)
```

```lean
theorem isProbabilityMeasure_seqMeasure (hnil : μ [] = 1) :
    IsProbabilityMeasure (seqMeasure μ)
```

```lean
/-- A finite measure on sequences is the `seqMeasure` of its own cylinder function. -/
theorem seqMeasure_measure_cyl (P : Measure Tape) [IsFiniteMeasure P] :
    seqMeasure (fun x => P (cyl x)) = P
```

```lean
/-- If `c * Q (cyl x) ≤ P (cyl x)` for every finite string `x`, then `c • Q ≤ P`: the
difference of the two cylinder functions is additive, so it is itself the cylinder function of
a measure `R`, and `P = c • Q + R`. -/
theorem smul_le_of_cyl_le {P Q : Measure Tape} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ x, c * Q (cyl x) ≤ P (cyl x)) : c • Q ≤ P
```


## `SOA/Solomonoff/Prefix/Semicomputable.lean`

```lean
class is closed under the
operations that the theory of prefix complexity uses all the time: sums, products, case
distinctions on a decidable condition, and countable sums over a second argument. These are the
"constructive semimeasure" manipulations of Gács's notes, §1.6.2 (for instance the marginal
`x ↦ ∑ y, m (x, y)` in Lemma 1.7.3).
```

```lean
/-- The sum of two fractions given as numerator/denominator pairs. -/
def pairAdd (p r : ℕ × ℕ) : ℕ × ℕ := (p.1 * r.2 + r.1 * p.2, p.2 * r.2)
```

```lean
/-- The product of two fractions given as numerator/denominator pairs. -/
def pairMul (p r : ℕ × ℕ) : ℕ × ℕ := (p.1 * r.1, p.2 * r.2)
```

```lean
theorem pairAdd_snd_ne_zero {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) : (pairAdd p r).2 ≠ 0
```

```lean
theorem pairMul_snd_ne_zero {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) : (pairMul p r).2 ≠ 0
```

```lean
theorem pairAdd_div {p r : ℕ × ℕ} (hp : p.2 ≠ 0) (hr : r.2 ≠ 0) :
    ((pairAdd p r).1 : ℝ≥0∞) / (pairAdd p r).2 = (p.1 : ℝ≥0∞) / p.2 + (r.1 : ℝ≥0∞) / r.2
```

```lean
theorem pairMul_div (p r : ℕ × ℕ) :
    ((pairMul p r).1 : ℝ≥0∞) / (pairMul p r).2 = (p.1 : ℝ≥0∞) / p.2 * ((r.1 : ℝ≥0∞) / r.2)
```

```lean
theorem primrec₂_pairAdd : Primrec₂ pairAdd
```

```lean
theorem primrec₂_pairMul : Primrec₂ pairMul
```

```lean
/-- The sum of the first `n` fractions of a sequence of numerator/denominator pairs. -/
def pairSum (g : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => pairAdd (pairSum g n) (g n)
```

```lean
theorem pairSum_snd_ne_zero {g : ℕ → ℕ × ℕ} (hg : ∀ i, (g i).2 ≠ 0) :
    ∀ n, (pairSum g n).2 ≠ 0
  | 0 => one_ne_zero
  | n + 1 => pairAdd_snd_ne_zero (pairSum_snd_ne_zero hg n) (hg n)
```

```lean
theorem pairSum_div {g : ℕ → ℕ × ℕ} (hg : ∀ i, (g i).2 ≠ 0) :
    ∀ n, ((pairSum g n).1 : ℝ≥0∞) / (pairSum g n).2 =
      ∑ i ∈ Finset.range n, ((g i).1 : ℝ≥0∞) / (g i).2
  | 0 => by simp [pairSum]
  | n + 1 => by
    rw [pairSum, pairAdd_div (pairSum_snd_ne_zero hg n) (hg n), pairSum_div hg n,
      Finset.sum_range_succ]
```

```lean
theorem computable₂_pairSum {γ : Type} [Primcodable γ] {g : γ → ℕ → ℕ × ℕ}
    (hg : Computable₂ g) : Computable₂ fun c n => pairSum (g c) n
```

```lean
/-- A function with computable rational values is lower semicomputable. -/
theorem of_computable {g : β → ℕ × ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => ((g b).1 : ℝ≥0∞) / (g b).2
```

```lean
theorem const_zero : LowerSemicomputable fun _ : β => (0 : ℝ≥0∞)
```

```lean
theorem const_one : LowerSemicomputable fun _ : β => (1 : ℝ≥0∞)
```

```lean
/-- `b ↦ 2^{-g b}` is lower semicomputable for computable `g`. -/
theorem inv_two_pow {g : β → ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => (2⁻¹ : ℝ≥0∞) ^ g b
```

```lean
/-- `b ↦ 2^{g b}` is lower semicomputable for computable `g`. -/
theorem two_pow {g : β → ℕ} (hg : Computable g) :
    LowerSemicomputable fun b => (2 : ℝ≥0∞) ^ g b
```

```lean
/-- **Sums of lower semicomputable functions are lower semicomputable.** -/
theorem add (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b + g b
```

```lean
/-- **Products of lower semicomputable functions are lower semicomputable.** -/
theorem mul (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b * g b
```

```lean
/-- A case distinction on a computable Boolean between lower semicomputable functions. -/
theorem ite {c : β → Bool} (hc : Computable c) (hf : LowerSemicomputable f)
    (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => if c b = true then f b else g b
```

```lean
/-- **Marginals over `ℕ` are lower semicomputable.** -/
theorem tsum_nat {f : β → ℕ → ℝ≥0∞} (hf : LowerSemicomputable fun p : β × ℕ => f p.1 p.2) :
    LowerSemicomputable fun b => ∑' n, f b n
```

```lean
/-- Extending a lower semicomputable function by `0` along `decode₂`. -/
theorem decode₂_elim {α : Type} [Primcodable α] {f : β → α → ℝ≥0∞}
    (hf : LowerSemicomputable fun p : β × α => f p.1 p.2) :
    LowerSemicomputable fun p : β × ℕ => (decode₂ α p.2).elim 0 (f p.1)
```

```lean
/-- **Marginals are lower semicomputable.** If `(b, x) ↦ f b x` is lower semicomputable, so is
`b ↦ ∑' x, f b x`. -/
theorem tsum {α : Type} [Primcodable α] {f : β → α → ℝ≥0∞}
    (hf : LowerSemicomputable fun p : β × α => f p.1 p.2) :
    LowerSemicomputable fun b => ∑' x, f b x
```

```lean
/-- The indicator of the graph of a partial computable function is lower semicomputable. -/
theorem indicator_mem {σ τ : Type} [Primcodable σ] [Primcodable τ] {f : σ →. τ}
    (hf : Partrec f) :
    LowerSemicomputable fun p : σ × τ => if p.2 ∈ f p.1 then (1 : ℝ≥0∞) else 0
```

```lean
/-- Stage `⟨encode q, s⟩` of the approximation of `2^{-K(y | z)}`: the weight `1 / 2^{|q|}` if
`W` is seen to output `y` on `q` under the condition `z` within `s` steps, and `0` otherwise. -/
noncomputable def kApprox (zy : γ × β) (i : ℕ) : ℕ × ℕ :=
  (decode (α := List Bool) i.unpair.1).elim (0, 1) fun q =>
    if stageEval W.comp i.unpair.2 (zy.1, q) = some zy.2 then (1, 2 ^ q.length) else (0, 1)
```

```lean
theorem kApprox_snd_ne_zero (zy : γ × β) (i : ℕ) : (W.kApprox zy i).2 ≠ 0
```

```lean
theorem computable₂_kApprox : Computable₂ W.kApprox
```

```lean
theorem twoPowNeg_K_eq_iSup (zy : γ × β) :
    twoPowNeg (W.K zy.1 zy.2) = ⨆ i, ((W.kApprox zy i).1 : ℝ≥0∞) / (W.kApprox zy i).2
```

```lean
/-- **`2^{-K(y | z)}` is lower semicomputable** in `(z, y)`, for every conditional prefix
machine. -/
theorem lowerSemicomputable_twoPowNeg_K :
    LowerSemicomputable fun zy : γ × β => twoPowNeg (W.K zy.1 zy.2)
```

```lean
/-- Kraft's inequality for conditional prefix complexity. -/
theorem tsum_twoPowNeg_K_le_one (z : γ) : ∑' y, twoPowNeg (W.K z y) ≤ 1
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


## `SOA/Solomonoff/ProgramLDependence.lean`

```lean
class of program-then-stream machines
(`IsProgramMachine`), and no such machine is `Universal` in the frozen sense
(`IsProgramMachine.not_universal`). The right notion there is `ProgramUniversal`: simulating
every program-then-stream machine. `prefixUniversalMachine` is program-universal
(`prefixUniversalMachine_programUniversal`). This file shows that within this class, as in the
monotone class (`universal_cond_unconstrained`), universality leaves one-shot conditional
predictions completely free.
```

```lean
theorem holds for **every** target `D`. Take `D` to be the constant machine that outputs
`[a, b]` (`isProgramMachine_const`): then `cond D [a] [b] = 1`, and there are program-universal
languages `L` whose `P_L(b | a)` is as close to `1` as we like
(`programUniversal_cond_tendsto_one`); with another `D`, as close to `0`. So the result is
not about anthropics in particular, and in particular it is not evidence for halfer or thirder
answers: it says that universality (in either class) does not constrain *one-shot* conditional
predictions at all. Any argument that SOA gives a definite answer to a single anthropic
question must constrain `L` beyond universality. The same holds for the monotone-class
```

```lean
theorem `universal_cond_unconstrained` used in `Incubator.lean`.
```

```lean
/-- `U` simulates every program-then-stream machine. -/
def ProgramUniversal (U : MonoMachine α) : Prop :=
  ∀ (T : MonoMachine α) (D : Set (List Bool)) (out : List Bool → ℕ → List α),
    IsProgramMachine T D out → ∃ c, Simulates U T c
```

```lean
theorem prefixUniversalMachine_programUniversal :
    ProgramUniversal (prefixUniversalMachine α)
```

```lean
theorem Universal.programUniversal {U : MonoMachine α} (hU : Universal U) :
    ProgramUniversal U
```

```lean
/-- A machine that simulates a program-universal machine is program-universal. -/
theorem Simulates.programUniversal {U V : MonoMachine α} {c : List Bool}
    (hUV : Simulates U V c) (hV : ProgramUniversal V) : ProgramUniversal U
```

```lean
theorem switch_programUniversal (k : ℕ) {U : MonoMachine α} (D : MonoMachine α)
    (hU : ProgramUniversal U) : ProgramUniversal (switch k U D)
```

```lean
theorem isProgramMachine_const (h : List α) :
    IsProgramMachine (MonoMachine.const h) {[]} (fun _ _ => h)
```

```lean
theorem isPrefixFree_singleton_nil : IsPrefixFree ({[]} : Set (List Bool))
```

```lean
theorem M_const {h x : List α} (hx : x <+: h) : M (MonoMachine.const h) x = 1
```

```lean
/-- Program-universality is not trivial: the silent machine cannot simulate a constant one. -/
theorem not_programUniversal_silent [Inhabited α] : ¬ ProgramUniversal (silentMachine α)
```

```lean
/-- Programs of the switch machine: `k` bits, then a program of `U` (after `k` zeros) or of
`D` (after any other `k` bits). -/
def switchPrograms (k : ℕ) (DU DD : Set (List Bool)) : Set (List Bool) :=
  {p | k ≤ p.length ∧ p.drop k ∈ (if p.take k = List.replicate k false then DU else DD)}
```

```lean
/-- Streams of the switch machine's programs. -/
def switchOut (k : ℕ) (outU outD : List Bool → ℕ → List α) (p : List Bool) (n : ℕ) : List α :=
  if p.take k = List.replicate k false then outU (p.drop k) n else outD (p.drop k) n
```

```lean
theorem isPrefixFree_switchPrograms (k : ℕ) {DU DD : Set (List Bool)} (hU : IsPrefixFree DU)
    (hD : IsPrefixFree DD) : IsPrefixFree (switchPrograms k DU DD)
```

```lean
theorem isProgramMachine_switch (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) :
    IsProgramMachine (switch k U D) (switchPrograms k DU DD) (switchOut k outU outD)
```

```lean
/-- The switch machine's `M` is Armstrong's `P_L` for the language `switchPrograms`. -/
theorem M_switch_eq_tsum (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) (hDU : IsPrefixFree DU) (hDD : IsPrefixFree DD)
    {h : List α} (hh : h ≠ []) :
    M (switch k U D) h = ∑' q : switchPrograms k DU DD,
      if ∃ n, h <+: switchOut k outU outD q n then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length
      else 0
```

```lean
/-- **Universality among program-then-stream machines does not constrain one-shot
predictions.** For any program-then-stream machine `D` over a prefix-free language and any `h`
with `M D h ≠ 0`, every `switch k (prefixUniversalMachine α) D` is a program-then-stream machine
over a prefix-free language and is program-universal, and its prediction of `h'` after `h`
tends to `D`'s. -/
theorem programUniversal_cond_unconstrained {D : MonoMachine α} {DD : Set (List Bool)}
    {outD : List Bool → ℕ → List α} (hD : IsProgramMachine D DD outD) (hDD : IsPrefixFree DD)
    (h h' : List α) (hM : M D h ≠ 0) :
    (∀ k, ProgramUniversal (switch k (prefixUniversalMachine α) D) ∧
      IsPrefixFree (switchPrograms k (prefixUniversalPrograms α) DD) ∧
      IsProgramMachine (switch k (prefixUniversalMachine α) D)
        (switchPrograms k (prefixUniversalPrograms α) DD)
        (switchOut k (fun q n => (universalMachine α).run (q ++ List.replicate n false)) outD)) ∧
      Tendsto (fun k => cond (switch k (prefixUniversalMachine α) D) h h') atTop
        (𝓝 (cond D h h'))
```

```lean
/-- The generic instance: for any letters `a`, `b`, program-universal languages predict `b`
after `a` with probability tending to `1`. -/
theorem programUniversal_cond_tendsto_one (a b : α) :
    (∀ k, ProgramUniversal (switch k (prefixUniversalMachine α) (MonoMachine.const [a, b]))) ∧
      Tendsto (fun k => cond (switch k (prefixUniversalMachine α) (MonoMachine.const [a, b]))
        [a] [b]) atTop (𝓝 1)
```


## `SOA/Solomonoff/Semicomputable.lean`

```lean
theorem primrec_bitWords : Primrec bitWords
```

```lean
theorem rec_countP_eq {γ : Type} [Inhabited γ] (L : List γ) (p : γ → Bool) :
    ∀ k ≤ L.length,
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + _root_.cond (p (L.getI i)) 1 0) k =
        (L.take k).countP p
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < L.length := hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk', List.countP_append,
      ← rec_countP_eq L p k hk'.le]
    simp [List.getI_eq_getElem L hk', Bool.cond_eq_ite]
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
theorem mul_inv_two_pow_eq_div (c n : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = (c : ℝ≥0∞) / ((bitWords n).length : ℕ)
```

```lean
/-- **Lower semicomputability of `M`** (Zvonkin–Levin): for every monotone machine `U`, the
function `h ↦ M U h` is lower semicomputable. -/
theorem lowerSemicomputable_M (U : MonoMachine α) : LowerSemicomputable (M U)
```


## `SOA/Solomonoff/SemicomputableStandard.lean`

```lean
/-- The textbook definition: `f` is the pointwise supremum of a computable increasing sequence of
nonnegative rationals `num / den` with `den ≠ 0`. -/
def StandardLowerSemicomputable (f : β → ℝ≥0∞) : Prop :=
  ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧ (∀ b n, (q b n).2 ≠ 0) ∧
    (∀ b, Monotone fun n => ((q b n).1 : ℝ≥0∞) / (q b n).2) ∧
    ∀ b, f b = ⨆ n, ((q b n).1 : ℝ≥0∞) / (q b n).2
```

```lean
theorem StandardLowerSemicomputable.lowerSemicomputable {f : β → ℝ≥0∞}
    (h : StandardLowerSemicomputable f) : LowerSemicomputable f
```

```lean
/-- A supremum of a computable family of rationals with nonzero denominators is lower
semicomputable in the standard sense (the family need not be increasing). -/
theorem StandardLowerSemicomputable.of_iSup {f : β → ℝ≥0∞} {g : β → ℕ → ℕ × ℕ}
    (hg : Computable₂ g) (hpos : ∀ b i, (g b i).2 ≠ 0)
    (hf : ∀ b, f b = ⨆ i, ((g b i).1 : ℝ≥0∞) / (g b i).2) : StandardLowerSemicomputable f
```

```lean
/-- Replace the stages with zero denominator: `(0, 0)` by `0 / 1` and `(a, 0)`, `a ≠ 0`, by
`a * n / 1`. -/
def clearDen (q : ℕ → ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  if (q n).2 = 0 then ((q n).1 * n, 1) else q n
```

```lean
theorem clearDen_snd_ne_zero (q : ℕ → ℕ × ℕ) (n : ℕ) : (clearDen q n).2 ≠ 0
```

```lean
theorem iSup_clearDen {q : ℕ → ℕ × ℕ} (hmono : Monotone fun n => ((q n).1 : ℝ≥0∞) / (q n).2) :
    ⨆ n, ((clearDen q n).1 : ℝ≥0∞) / (clearDen q n).2 = ⨆ n, ((q n).1 : ℝ≥0∞) / (q n).2
```

```lean
/-- **The frozen definition is the standard one.** Every `LowerSemicomputable` function is lower
semicomputable in the textbook sense, with nonzero denominators; no finiteness assumption is
needed. -/
theorem LowerSemicomputable.standard {f : β → ℝ≥0∞} (hf : LowerSemicomputable f) :
    StandardLowerSemicomputable f
```

```lean
/-- The definition used throughout `SOA.Solomonoff` and the textbook definition agree. -/
theorem lowerSemicomputable_iff_standard {f : β → ℝ≥0∞} :
    LowerSemicomputable f ↔ StandardLowerSemicomputable f
```

```lean
/-- With nonzero denominators every stage is a finite number, and each `r < f b` is exceeded at
some stage: the usual "the set of rationals below `f b` is enumerable" reading. -/
theorem StandardLowerSemicomputable.exists_lt_of_lt {f : β → ℝ≥0∞}
    (h : StandardLowerSemicomputable f) : ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧
      (∀ b n, ((q b n).1 : ℝ≥0∞) / (q b n).2 ≠ ⊤) ∧
      ∀ b (r : ℝ≥0∞), r < f b ↔ ∃ n, r < ((q b n).1 : ℝ≥0∞) / (q b n).2
```


## `SOA/Solomonoff/SymmetryOfInformation.lean`

```lean
theorem in sum form (`PrefixMachine.Optimal.tsum_programs_le`), the programs `r`
of `P` whose output has first component `x` have total weight at most `2 ^ c * 2^{-K(x)}`. Under
the condition `(x, k)`, request a program of length `|r| + c - k` for `y` whenever `P` is seen
to halt on `r` with output `(x, y)` (`SymmetryOfInformation.requests`). For `k = K(x)` the
requests weigh at most `1`, so conditional Kraft–Chaitin (`CondPrefixMachine.K_ofRequests_le`)
honours all of them: `K(x) + K(y | x, K(x)) ≤ K(x, y) + c`
(`PrefixMachine.Optimal.exists_condPrefixMachine`). For other `k` the requests may overflow,
which the allocator tolerates.
```

```lean
/-- Post-compose a prefix machine with a computable map. -/
def PrefixMachine.map (V : PrefixMachine α) (f : α → β) (hf : Computable f) : PrefixMachine β where
  run q := (V.run q).map f
  prefixFree := V.prefixFree
  comp := V.comp.map (hf.comp Computable.snd).to₂
```

```lean
/-- Pre-compose a conditional prefix machine with a computable map of conditions. -/
def CondPrefixMachine.comap (W : CondPrefixMachine γ β) (g : γ' → γ) (hg : Computable g) :
    CondPrefixMachine γ' β where
  run z := W.run (g z)
  prefixFree z := W.prefixFree (g z)
  comp := W.comp.comp (hg.comp Computable.fst) Computable.snd
```

```lean
theorem CondPrefixMachine.K_comap (W : CondPrefixMachine γ β) (g : γ' → γ)
    (hg : Computable g) (z : γ') (y : β) : (W.comap g hg).K z y = W.K (g z) y := rfl
```

```lean
/-- `r` splits as a `V`-program `p` for `x` followed by a `W`-program for `y` given `(x, p)`. -/
def Splits (r : List Bool) (x : α) (y : β) : Prop :=
  ∃ j ≤ r.length, x ∈ V.run (r.take j) ∧ y ∈ W.run (x, r.take j) (r.drop j)
```

```lean
theorem Splits.unique {r : List Bool} {x x' : α} {y y' : β} (h : Splits V W r x y)
    (h' : Splits V W r x' y') : (x, y) = (x', y')
```

```lean
/-- The last prefix length of `r` at which `V` has halted within `s` steps. -/
noncomputable def pairIdx (r : List Bool) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun j => (stageEval V.comp s (r.take j)).isSome) r.length
```

```lean
/-- Stage `s` of the pairing machine. -/
noncomputable def pairStage (r : List Bool) (s : ℕ) : Option (α × β) :=
  (stageEval V.comp s (r.take (V.pairIdx r s))).bind fun x =>
    (stageEval W.comp s ((x, r.take (V.pairIdx r s)), r.drop (V.pairIdx r s))).map fun y => (x, y)
```

```lean
theorem pairStage_sound {r : List Bool} {s : ℕ} {x : α} {y : β}
    (h : pairStage V W r s = some (x, y)) : Splits V W r x y
```

```lean
theorem pairStage_complete {r : List Bool} {x : α} {y : β} (h : Splits V W r x y) :
    ∃ s, pairStage V W r s = some (x, y)
```

```lean
theorem primrec_pairStage : Primrec₂ (pairStage V W)
```

```lean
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
      have …
```

```lean
theorem mem_run_pairWith {r : List Bool} {x : α} {y : β} :
    (x, y) ∈ (V.pairWith W).run r ↔ Splits V W r x y
```

```lean
/-- A program for `x` followed by a program for `y` given `x` and that program is a program for
the pair. -/
theorem KP_pairWith_le {p q : List Bool} {x : α} {y : β} (hx : x ∈ V.run p)
    (hy : y ∈ W.run (x, p) q) : (V.pairWith W).KP (x, y) ≤ (p.length + q.length : ℕ)
```

```lean
/-- **Symmetry of information, easy direction.** For an optimal prefix machine `P` on pairs:
`K(x, y) ≤ |p| + K(y | x, p) + c` for every `V`-program `p` of `x`. -/
theorem PrefixMachine.Optimal.KP_pair_le {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × List Bool) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (p : List Bool), x ∈ V.run p →
      P.KP (x, y) ≤ p.length + W.K (x, p) y + c
```

```lean
/-- **Symmetry of information, easy direction**, conditioning on `x` and the length of its
program: `K(x, y) ≤ K(x) + K(y | x, K(x)) + c`. -/
theorem PrefixMachine.Optimal.KP_pair_le_length {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × ℕ) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (k : ℕ), V.KP x = k → P.KP (x, y) ≤ k + W.K (x, k) y + c
```

```lean
/-- `s` is the first stage at which `P` is seen to halt on `r`. -/
noncomputable def firstHalt (s : ℕ) (r : List Bool) : Bool :=
  (stageEval P.comp s r).isSome && (s == 0 || !(stageEval P.comp (s - 1) r).isSome)
```

```lean
/-- The request made at stage `⟨r, s⟩` under the condition `(x, k)`, given that `P` outputs `xy`
on `r`. -/
noncomputable def requestAt (xk : α × ℕ) (s : ℕ) (r : List Bool) (xy : α × β) : Option (ℕ × β) :=
  bif firstHalt P s r && (decide (encode xy.1 = encode xk.1) && decide (xk.2 ≤ r.length + c)) then
    some (r.length + c - xk.2, xy.2)
  else none
```

```lean
/-- The requests under the condition `(x, k)`: a program of length `|r| + c - k` for `y`, for
each program `r` of `P` with output `(x, y)`, issued at the stage where `r` first halts. -/
noncomputable def requests (xk : α × ℕ) (n : ℕ) : Option (ℕ × β) :=
  (decode₂ (List Bool) n.unpair.1).bind fun r =>
    (stageEval P.comp n.unpair.2 r).bind (requestAt P c xk n.unpair.2 r)
```

```lean
theorem computable₂_requests : Computable₂ (requests P c)
```

```lean
theorem firstHalt_unique {s s' : ℕ} {r : List Bool} (h : firstHalt P s r = true)
    (h' : firstHalt P s' r = true) : s = s'
```

```lean
/-- Every program `r` of `P` with output `(x, y)` and `k ≤ |r| + c` triggers a request. -/
theorem exists_requests_eq {r : List Bool} {x : α} {y : β} {k : ℕ} (hr : (x, y) ∈ P.run r)
    (hk : k ≤ r.length + c) : ∃ n, requests P c (x, k) n = some (r.length + c - k, y)
```

```lean
theorem inv_two_pow_sub {m k : ℕ} (c : ℕ) (h : k ≤ m + c) :
    (2⁻¹ : ℝ≥0∞) ^ (m + c - k) = 2 ^ k * 2⁻¹ ^ c * 2⁻¹ ^ m
```

```lean
/-- The requests under the condition `(x, k)` weigh at most `2 ^ k * 2^{-c}` times the total
weight of the programs of `P` whose output has first component `x`. -/
theorem tsum_reqWeight_requests_le (x : α) (k : ℕ) :
    ∑' n, reqWeight (lengths (requests P c (x, k)) n) ≤
      2 ^ k * 2⁻¹ ^ c * ∑' r : List Bool,
        (if x ∈ (P.map Prod.fst Computable.fst).run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0)
```

```lean
/-- **Symmetry of information, hard direction.** For an optimal prefix machine `V` and any
prefix machine `P` on pairs there is a conditional prefix machine `W₀` with
`K(x) + K_{W₀}(y | x, K(x)) ≤ K_P(x, y) + c`. -/
theorem PrefixMachine.Optimal.exists_condPrefixMachine {V : PrefixMachine α} (hV : V.Optimal)
    (P : PrefixMachine (α × β)) :
    ∃ (W₀ : CondPrefixMachine (α × ℕ) β) (c : ℕ), ∀ (x : α) (y : β) (k : ℕ), V.KP x = k →
      k + W₀.K (x, k) y ≤ P.KP (x, y) + c
```

```lean
/-- **Symmetry of information** (Kolmogorov–Levin; Gács, Chaitin for prefix complexity). For
optimal prefix machines `P` on pairs and `V` on first components, and an optimal conditional
prefix machine `W`:

  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)`. -/
theorem symmetry_of_information {P : PrefixMachine (α × β)} (hP : P.Optimal)
    {V : PrefixMachine α} (hV : V.Optimal) {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (y : β),
      P.KP (x, y) ≤ V.KP x + W.K (x, (V.KP x).toNat) y + c ∧
        V.KP x + W.K (x, (V.KP x).toNat) y ≤ P.KP (x, y) + c
```


## `SOA/Solomonoff/TwoPowNeg.lean`

```lean
theorem twoPowNeg_zero : twoPowNeg 0 = 1
```

```lean
/-- `2^{-(a+b)} = 2^{-a} * 2^{-b}`. -/
theorem twoPowNeg_add (a b : ℕ∞) : twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b
```

```lean
theorem twoPowNeg_le_one (k : ℕ∞) : twoPowNeg k ≤ 1
```

```lean
theorem twoPowNeg_ne_top (k : ℕ∞) : twoPowNeg k ≠ ⊤
```

```lean
theorem twoPowNeg_eq_zero_iff {k : ℕ∞} : twoPowNeg k = 0 ↔ k = ⊤
```

```lean
/-- Multiplying by `2 ^ c` undoes adding `c` to the exponent. -/
theorem two_pow_mul_twoPowNeg_add (k : ℕ∞) (c : ℕ) :
    2 ^ c * twoPowNeg (k + c) = twoPowNeg k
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


## `SOA/Stream/Divergence.lean`

```lean
/-- The Bhattacharyya coefficient of `ν` and `μ` on histories of length `n`. -/
noncomputable def bhattacharyya (ν μ : List Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength n, √(ν x * μ x)
```

```lean
theorem bhattacharyya_nonneg (ν μ : List Bool → ℝ) (n : ℕ) : 0 ≤ bhattacharyya ν μ n
```

```lean
/-- The Cauchy–Schwarz inequality for two pairs. -/
theorem sqrt_mul_add_sqrt_mul_le {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀)
    (hb₁ : 0 ≤ b₁) : √(a₀ * b₀) + √(a₁ * b₁) ≤ √((a₀ + a₁) * (b₀ + b₁))
```

```lean
/-- **Vanishing Bhattacharyya coefficient separates.** Let `P` be a probability measure on
binary streams and `ν` a semimeasure. If the Bhattacharyya coefficient of `ν` against `P` on
histories of length `n` tends to `0`, then the likelihood ratio `ν(z₁…zₙ) / P(z₁…zₙ)` tends to `0`
along `P`-almost every stream `z`. -/
theorem ae_tendsto_div_prefixMass_of_bhattacharyya (P : Measure Tape) [IsProbabilityMeasure P]
    {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (hB : Tendsto (bhattacharyya ν (prefixMass P)) atTop (𝓝 0)) :
    ∀ᵐ z ∂P, Tendsto (fun n => ν (z.take n) / prefixMass P (z.take n)) atTop (𝓝 0)
```

```lean
/-- The measure on infinite binary streams generated by a kernel. It gives the histories their
path probabilities when the kernel is stochastic (`Kernel.law_cyl`). For a kernel that is not
stochastic it is still a probability measure (`isProbabilityMeasure_law` has no hypothesis), but
it is then unrelated to `pathProb`; every result about `law` here assumes `IsStochastic`. -/
noncomputable def law : Measure Tape := seqMeasure κ.pathProb
```

```lean
theorem pathProb_additive (hκ : κ.IsStochastic) (x : List Bool) :
    κ.pathProb (x ++ [false]) + κ.pathProb (x ++ [true]) = κ.pathProb x
```

```lean
/-- The law of a stochastic kernel gives the histories their path probabilities. -/
theorem law_cyl (hκ : κ.IsStochastic) (x : List Bool) : κ.law (cyl x) = κ.pathProb x
```

```lean
theorem prefixMass_law (hκ : κ.IsStochastic) :
    prefixMass κ.law = fun x => (κ.pathProb x).toReal
```

```lean
/-- The one-step affinity `∑ b, √(κ x b * κ' x b)` of two prediction rules at the node `x`. It
is at most `1`, with equality exactly when both are probability distributions and agree. -/
noncomputable def affinity (x : List Bool) : ℝ :=
  ∑ b, √((κ x b).toReal * (κ' x b).toReal)
```

```lean
theorem affinity_comm (x : List Bool) : affinity κ κ' x = affinity κ' κ x
```

```lean
theorem toReal_pathProb_append_singleton (x : List Bool) (b : Bool) :
    (κ.pathProb (x ++ [b])).toReal = (κ.pathProb x).toReal * (κ x b).toReal
```

```lean
/-- The Bhattacharyya coefficient of two kernels is at most the product of bounds on their
one-step affinities. -/
theorem bhattacharyya_pathProb_le {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length) (n : ℕ) :
    bhattacharyya (fun x => (κ'.pathProb x).toReal) (fun x => (κ.pathProb x).toReal) n ≤
      ∏ k ∈ Finset.range n, ρ k
```

```lean
/-- **History separates rules that keep disagreeing.** Let `κ` (the truth, stochastic) and `κ'`
be prediction rules whose one-step affinity at every node of depth `k` is at most `ρ k`, with
`∏ ρ k → 0`. Then along almost every stream generated by `κ`, the likelihood ratio of `κ'` to
`κ` tends to `0`. -/
theorem ae_tendsto_pathProb_div (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) :
    ∀ᵐ z ∂κ.law,
      Tendsto (fun n => κ'.pathProb (z.take n) / κ.pathProb (z.take n)) atTop (𝓝 0)
```

```lean
/-- Along almost every stream of a stochastic kernel, every history has positive probability. -/
theorem ae_forall_pathProb_ne_zero (hκ : κ.IsStochastic) :
    ∀ᵐ z ∂κ.law, ∀ n, κ.pathProb (z.take n) ≠ 0
```

```lean
/-- The posterior weight of `κ` against a single rival, in terms of the likelihood ratio. -/
theorem posterior_pair (a₀ a₁ : ℝ≥0∞) {x : List Bool} (h0 : κ.pathProb x ≠ 0) :
    posterior (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then κ'.pathProb else κ.pathProb) false x =
      a₀ / (a₀ + a₁ * (κ'.pathProb x / κ.pathProb x))
```

```lean
/-- **The true rule takes all the posterior weight.** Under the hypotheses of
`ae_tendsto_pathProb_div`, in the mixture of `κ` and `κ'` with weights `a₀ ≠ 0` and `a₁`, the
posterior weight of `κ` tends to `1` along almost every stream generated by `κ`. -/
theorem ae_tendsto_posterior_one (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) {a₀ a₁ : ℝ≥0∞}
    (ha₀ : a₀ ≠ 0) (ha₀' : a₀ ≠ ⊤) (ha₁ : a₁ ≠ ⊤) :
    ∀ᵐ z ∂κ.law, Tendsto (fun n => posterior (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then κ'.pathProb else κ.pathProb) false (z.take n)) atTop (𝓝 1)
```

```lean
/-- **Validation of the true rule** (§1.4). Under the hypotheses of `ae_tendsto_pathProb_div`,
for the prior that mixes the true rule `κ` and the rival `κ'`, almost every stream generated by
`κ` eventually validates `κ` at every level `ε > 0`. -/
theorem ae_eventually_validates (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) {a₀ a₁ : ℝ≥0∞}
    (ha₀ : a₀ ≠ 0) (ha : a₀ + a₁ ≤ 1) :
    ∀ᵐ z ∂κ.law, ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≤ 1 → ∀ᶠ n in atTop,
      Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then κ'.pathProb else κ.pathProb)) κ.pathProb (z.take n) ε
```


## `SOA/Stream/Exception.lean`

```lean
/-- A history of length at most `m` has no proper prefix of length `m`. -/
theorem notMem_length_eq_of_prefix {α : Type*} {m : ℕ} {h : List α} (hm : h.length ≤ m)
    (x : List α) (a : α) (hx : x ++ [a] <+: h) : x ∉ {y : List α | y.length = m}
```

```lean
/-- The rule that follows `κ` except at the nodes in `S`, where it follows `κ'`. -/
noncomputable def exceptOn (κ κ' : Kernel α) (S : Set (List α)) : Kernel α where
  toFun x := if x ∈ S then κ' x else κ x
  sum_le_one x := by
    split_ifs
    exacts [κ'.sum_le_one x, κ.sum_le_one x]
```

```lean
/-- The rule that follows `κ` except at time `m`, where it follows `κ'`. -/
noncomputable abbrev exceptAt (κ κ' : Kernel α) (m : ℕ) : Kernel α :=
  κ.exceptOn κ' {y | y.length = m}
```

```lean
theorem exceptOn_apply_of_mem {x : List α} (hx : x ∈ S) (a : α) :
    κ.exceptOn κ' S x a = κ' x a
```

```lean
theorem exceptOn_apply_of_notMem {x : List α} (hx : x ∉ S) (a : α) :
    κ.exceptOn κ' S x a = κ x a
```

```lean
/-- **Before the exception, no difference.** If no proper prefix of `h` is an exceptional node,
the exception rule gives `h` the same probability as the global rule. -/
theorem pathProb_exceptOn {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) :
    (κ.exceptOn κ' S).pathProb h = κ.pathProb h
```

```lean
/-- An exception at time `m` is invisible in histories of length at most `m`. -/
theorem pathProb_exceptAt {m : ℕ} {h : List α} (hm : h.length ≤ m) :
    (κ.exceptAt κ' m).pathProb h = κ.pathProb h
```

```lean
/-- **After the exception, one bounded factor.** Once the outcome `b` of the event at time `m`
has been seen after the history `x`, the likelihoods of the exception rule and of the global rule
differ by the factor `κ' x b / κ x b`, whatever is observed later. -/
theorem pathProb_exceptAt_append_cons {m : ℕ} {x : List α} (hx : x.length = m) (b : α)
    (t : List α) :
    (κ.exceptAt κ' m).pathProb (x ++ b :: t) * κ x b = κ.pathProb (x ++ b :: t) * κ' x b
```

```lean
/-- After the designated event, the exception rule and the global rule make the same
predictions. -/
theorem cond_pathProb_exceptAt {m : ℕ} {x : List α} (hx : m < x.length)
    (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0) (h' : List α) :
    cond (κ.exceptAt κ' m).pathProb x h' = cond κ.pathProb x h'
```

```lean
/-- **A past exception is validated together with the global rule** (§2.2.1: models that differ
only where the history can no longer go are validated together, or neither is). -/
theorem validates_exceptAt_iff {ν : List α → ℝ≥0∞} {m : ℕ} {x : List α} (hx : m < x.length)
    (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0) {ε : ℝ≥0∞} :
    Validates ν (κ.exceptAt κ' m).pathProb x ε ↔ Validates ν κ.pathProb x ε
```

```lean
/-- **The odds of an exception rule do not move.** In any mixture containing a global rule
(index `g`) and an exception rule built on it (index `e`), after a history that has not passed
an exceptional node the posterior odds of the two are the prior odds. -/
theorem posterior_exceptOn_div (hg : ν g = κ.pathProb) (he : ν e = (κ.exceptOn κ' S).pathProb)
    {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    (hmix : mixture a ν h ≠ 0) (hmix' : mixture a ν h ≠ ⊤) :
    posterior a ν e h / posterior a ν g h = a e / a g
```

```lean
/-- **The weight of an exception rule is at most its prior share.** In any mixture containing a
global rule and an exception rule built on it, after a history that has not passed an
exceptional node the posterior weight of the exception rule is at most `a e / (a e + a g)`. -/
theorem posterior_exceptOn_le (hne : e ≠ g) (hg : ν g = κ.pathProb)
    (he : ν e = (κ.exceptOn κ' S).pathProb) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0) :
    posterior a ν e h ≤ a e / (a e + a g)
```

```lean
/-- **The prediction at the designated event.** In the mixture of a global rule (weight `a₀`)
and an exception rule built on it (weight `a₁`), the predicted probability of `b` at an
exceptional node `h` that is the first on its path is the prior-weighted average of the two
rules. The history plays no part. -/
theorem cond_mixture_exceptOn_singleton (a₀ a₁ : ℝ≥0∞) {h : List α}
    (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (hh : h ∈ S) (h0 : κ.pathProb h ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) h [b] =
      (a₀ * κ h b + a₁ * κ' h b) / (a₀ + a₁)
```

```lean
/-- **Which of the two is validated is decided by the prior weights.** In the mixture of a
stochastic global rule (weight `a₀`) and an exception rule built on it (weight `a₁`), a history
that has not passed an exceptional node validates the global rule at every level
`ε ≥ a₁ / (a₀ + a₁)`. -/
theorem validates_of_exceptOn (hκ : κ.IsStochastic) {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1)
    (ha₀ : a₀ ≠ 0) {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) (h0 : κ.pathProb h ≠ 0)
    {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε1 : ε ≤ 1) :
    Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
      (fun i => bif i then (κ.exceptOn κ' S).pathProb else κ.pathProb)) κ.pathProb h ε
```

```lean
/-- The mixture of three hypotheses: the global rule `κ`, a rival global rule `κ'`, and a third
hypothesis `χ`. -/
theorem mixture_three (a : Fin 3 → ℝ≥0∞) (χ : List Bool → ℝ≥0∞) (x : List Bool) :
    mixture a ![κ.pathProb, κ'.pathProb, χ] x =
      a 0 * κ.pathProb x + a 1 * κ'.pathProb x + a 2 * χ x
```

```lean
/-- **The exception keeps its prior share.** Let `κ` be the true global rule and `κ'` a rival
global rule that the history refutes (hypotheses of `ae_tendsto_pathProb_div`). Mix `κ`, `κ'` and
an exception rule `κ.exceptOn κ' S` with weights `a 0`, `a 1`, `a 2`. Along almost every stream
generated by `κ`, for every `δ > 0` and all large `n`: for *every* set `S` of exceptional nodes
not yet reached by time `n`, the posterior weight of the exception rule after `n` observations
lies between `a 2 / (a 0 + a 2 + a 1 * δ)` and `a 2 / (a 2 + a 0)`. For an `S` that the path
never meets, this is convergence to the prior share `a 2 / (a 2 + a 0)` as `n → ∞`; for an `S`
on the path it holds only up to the time `S` is reached. -/
theorem ae_exception_posterior (hκ : κ.IsStochastic) {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hgap : ∀ x, affinity κ κ' x ≤ ρ x.length)
    (hρ : Tendsto (fun n => ∏ k ∈ Finset.range n, ρ k) atTop (𝓝 0)) (a : Fin 3 → ℝ≥0∞) :
    ∀ᵐ z ∂κ.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ᶠ n in atTop, ∀ S : Set (List Bool),
      (∀ k < n, z.take k ∉ S) →
      a 2 / (a 0 + a 2 + a 1 * δ) ≤
          posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ∧
        posterior a ![κ.pathProb, κ'.pathProb, (κ.exceptOn κ' S).pathProb] 2 (z.take n) ≤
          a 2 / (a 2 + a 0)
```


## `SOA/Stream/Experiment.lean`

```lean
/-- An existence-relevant experiment: a prior over finitely many worlds, the candidate observers
who exist in each world, and the outcome that a surviving observer sees afterwards. -/
structure Experiment (W O α : Type*) [Fintype W] where
  /-- The prior probability of each world. -/
  prior : W → ℝ≥0∞
  /-- The prior is a probability distribution. -/
  sum_prior : ∑ w, prior w = 1
  /-- The candidate observers who exist in each world. -/
  alive : W → Finset O
  /-- What the observer `o` sees in the world `w`, if it exists there. -/
  reveal : W → O → α
```

```lean
/-- A bridge for an experiment: in each world, a sub-probability distribution on the observers
who exist there. The missing mass belongs to programs that output nobody's stream. -/
structure Bridge (E : Experiment W O α) where
  /-- The weight of outputting observer `o`'s stream in world `w`. -/
  sel : W → O → ℝ≥0∞
  /-- In every world the selection weights have total mass at most `1`. -/
  sum_le_one : ∀ w, ∑ o, sel w o ≤ 1
  /-- Only the stream of an observer who exists can be output. -/
  sel_eq_zero : ∀ w o, o ∉ E.alive w → sel w o = 0
```

```lean
/-- The total weight of the observers selected in the world `w`. -/
noncomputable def mass (b : E.Bridge) (w : W) : ℝ≥0∞ := ∑ o, b.sel w o
```

```lean
/-- The sub-probability that the stream that is output next shows the outcome `a`. -/
noncomputable def emit (b : E.Bridge) (a : α) : ℝ≥0∞ :=
  ∑ w, E.prior w * ∑ o, if E.reveal w o = a then b.sel w o else 0
```

```lean
/-- When all observers of a world see the same thing, the bridge matters only through its
mass. -/
theorem emit_eq_of_reveal_const (b : E.Bridge) (r : W → α) (hr : ∀ w o, E.reveal w o = r w)
    (a : α) : b.emit a = ∑ w, if r w = a then E.prior w * b.mass w else 0
```

```lean
theorem sum_emit (b : E.Bridge) : ∑ a, b.emit a = ∑ w, E.prior w * b.mass w
```

```lean
theorem sum_emit_le_one (b : E.Bridge) : ∑ a, b.emit a ≤ 1
```

```lean
/-- The rule that applies the bridge at every experiment. It is a sub-probability kernel: the
stream ends when nobody is selected. -/
noncomputable def rule (b : E.Bridge) : Kernel α := ⟨fun _ => b.emit, fun _ => b.sum_emit_le_one⟩
```

```lean
/-- The normalised rule: the bridge conditioned on selecting somebody. -/
noncomputable def normalizedRule (b : E.Bridge) : Kernel α where
  toFun _ a := b.emit a / ∑ a', b.emit a'
  sum_le_one _ := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact ENNReal.div_self_le_one
```

```lean
/-- The **address bridge**: name one of the candidate observers uniformly; if nobody is there,
output nothing. -/
noncomputable def addressBridge : E.Bridge where
  sel w o := if o ∈ E.alive w then (Fintype.card O : ℝ≥0∞)⁻¹ else 0
  sum_le_one w := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast (Finset.card_le_univ _).trans' (Finset.card_le_card Finset.inter_subset_right)
  sel_eq_zero w o ho := ite_eq_right ho
```

```lean
/-- The **census bridge**: list the observers who exist and pick one uniformly. -/
noncomputable def censusBridge : E.Bridge where
  sel w o := if o ∈ E.alive w then ((E.alive w).card : ℝ≥0∞)⁻¹ else 0
  sum_le_one w := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ENNReal.div_self_le_one
  sel_eq_zero w o ho := ite_eq_right ho
```

```lean
/-- The address bridge selects somebody with probability proportional to the number of observers
(the SIA weighting). -/
theorem mass_addressBridge (w : W) :
    E.addressBridge.mass w = (E.alive w).card / Fintype.card O
```

```lean
/-- The census bridge always selects somebody when somebody exists, whatever their number (the
SSA weighting). -/
theorem mass_censusBridge {w : W} (hw : (E.alive w).Nonempty) : E.censusBridge.mass w = 1
```

```lean
/-- A history of the rule of a bridge has the product of the one-experiment probabilities. -/
theorem Bridge.pathProb_rule [Fintype α] [DecidableEq α] (b : E.Bridge) (l : List α) :
    b.rule.pathProb l = (l.map b.emit).prod
```

```lean
/-- The world in which the experiment is run `n` times independently. A candidate observer is a
lineage: one candidate of the single experiment at every stage. It exists when every stage's
candidate does, and it sees all `n` outcomes. -/
noncomputable def pow (n : ℕ) : Experiment (Fin n → W) (Fin n → O) (Fin n → α) where
  prior ω := ∏ i, E.prior (ω i)
  sum_prior := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [E.sum_prior]
  alive ω := Fintype.piFinset fun i => E.alive (ω i)
  reveal ω o i := E.reveal (ω i) (o i)
```

```lean
/-- The bridge on the repeated world that applies `b` at every stage. -/
noncomputable def Bridge.pow (b : E.Bridge) (n : ℕ) : (E.pow n).Bridge where
  sel ω o := ∏ i, b.sel (ω i) (o i)
  sum_le_one ω := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_le_one fun i _ => b.sum_le_one _
  sel_eq_zero ω o ho := by
    obtain ⟨i, hi⟩ : ∃ i, o i ∉ E.alive (ω i) := by
      by_contra hcon
      exact ho (Fintype.mem_piFinset.2 fun i => not_not.1 fun hi => hcon ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (b.sel_eq_zero _ _ hi)
```

```lean
theorem Bridge.mass_pow (b : E.Bridge) (n : ℕ) (ω : Fin n → W) :
    (b.pow n).mass ω = ∏ i, b.mass (ω i)
```

```lean
/-- **Repetition.** On the `n`-fold world, the bridge that applies `b` at every stage shows the
outcomes `x 0, …, x (n-1)` with the product of the one-experiment probabilities. -/
theorem Bridge.emit_pow [DecidableEq α] (b : E.Bridge) (n : ℕ) (x : Fin n → α) :
    (b.pow n).emit x = ∏ i, b.emit (x i)
```

```lean
/-- **The rule of a bridge is the bridge on the repeated world.** The probability that the rule
`b.rule` assigns to a history of `n` outcomes is the probability that the `n`-fold world, with `b`
applied at every stage, shows that history. -/
theorem Bridge.pathProb_rule_ofFn [Fintype α] [DecidableEq α] (b : E.Bridge) (n : ℕ)
    (x : Fin n → α) : b.rule.pathProb (List.ofFn x) = (b.pow n).emit x
```

```lean
/-- The address bridge of the repeated world (a uniformly random lineage address) applies the
address bridge at every stage. -/
theorem addressBridge_pow_sel (n : ℕ) (ω : Fin n → W) (o : Fin n → O) :
    (E.pow n).addressBridge.sel ω o = (E.addressBridge.pow n).sel ω o
```

```lean
/-- The census bridge of the repeated world (a uniformly random existing lineage) applies the
census bridge at every stage. -/
theorem censusBridge_pow_sel (n : ℕ) (ω : Fin n → W) (o : Fin n → O) :
    (E.pow n).censusBridge.sel ω o = (E.censusBridge.pow n).sel ω o
```

```lean
/-- **The global address rule.** Naming a lineage address uniformly in the `n`-fold world shows
the history `x` with the probability that the address rule assigns to it. -/
theorem pathProb_address_rule_ofFn [Fintype α] [DecidableEq α] (n : ℕ) (x : Fin n → α) :
    E.addressBridge.rule.pathProb (List.ofFn x) = (E.pow n).addressBridge.emit x
```

```lean
/-- **The global census rule.** Picking uniformly among the lineages that exist in the `n`-fold
world shows the history `x` with the probability that the census rule assigns to it. -/
theorem pathProb_census_rule_ofFn [Fintype α] [DecidableEq α] (n : ℕ) (x : Fin n → α) :
    E.censusBridge.rule.pathProb (List.ofFn x) = (E.pow n).censusBridge.emit x
```

```lean
/-- **With one candidate observer the address and the census bridge coincide.** Evidence of the
kind "would I exist?" (one candidate, who exists in some worlds only) is treated identically by
the two bridges. -/
theorem addressBridge_sel_eq_censusBridge_sel (F : Experiment W Unit α) (w : W) (o : Unit) :
    F.addressBridge.sel w o = F.censusBridge.sel w o
```

```lean
/-- So the two bridges give the same rule on a single-observer experiment. -/
theorem addressBridge_rule_eq_censusBridge_rule (F : Experiment W Unit α) :
    F.addressBridge.rule = F.censusBridge.rule
```

```lean
/-- Armstrong's situation as a stream rule: at every stage the observer passes the
single-observer existence filter `F` (on which the bridge does not matter), except at stage `m`,
where the experiment is `G`, with candidate observers `O`, and the bridge `b` is applied. -/
noncomputable def filterThenEvent (F : Experiment W Unit α) {G : Experiment W' O α}
    (b : G.Bridge) (m : ℕ) : Kernel α :=
  F.addressBridge.rule.exceptAt b.rule m
```

```lean
/-- **No history of existence filters separates address from census.** Up to the multi-observer
event, the address version and the census version of the rule give every history the same
probability. -/
theorem pathProb_filterThenEvent_eq {x : List α} (hx : x.length ≤ m) :
    (filterThenEvent F G.addressBridge m).pathProb x =
      (filterThenEvent F G.censusBridge m).pathProb x
```

```lean
theorem mixture_filterThenEvent (a₀ a₁ : ℝ≥0∞) {x : List α} (hx : x.length ≤ m) :
    mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) x =
      (a₀ + a₁) * F.addressBridge.rule.pathProb x
```

```lean
/-- **Frozen odds.** In the prior that mixes the address version (weight `a₀`) and the census
version (weight `a₁`), after any history of at most `m` existence filters the posterior odds of
address against census are the prior odds. -/
theorem posterior_address_div_census {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≠ 0) (ha' : a₀ + a₁ ≠ ⊤)
    {x : List α} (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    posterior (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) false x /
      posterior (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb) true x = a₀ / a₁
```

```lean
/-- **The multi-observer event is predicted by the prior mixture.** After `m` existence filters,
the predicted probability of the outcome `b` of the event is the average of the address and the
census probabilities of `b`, with the *prior* weights. The filters have taught nothing about
which bridge to use. -/
theorem cond_mixture_filterThenEvent (a₀ a₁ : ℝ≥0∞) {x : List α} (hx : x.length = m)
    (h0 : F.addressBridge.rule.pathProb x ≠ 0) (b : α) :
    cond (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then (filterThenEvent F G.censusBridge m).pathProb
          else (filterThenEvent F G.addressBridge m).pathProb)) x [b] =
      (a₀ * G.addressBridge.emit b + a₁ * G.censusBridge.emit b) / (a₀ + a₁)
```

```lean
/-- The rule on coin streams that shows heads (`true`) with probability `p` and tails with
probability `q` at every step; the stream ends with the remaining probability. -/
noncomputable def coinRule (p q : ℝ≥0) (h : p + q ≤ 1) : Kernel Bool where
  toFun _ b := bif b then (p : ℝ≥0∞) else q
  sum_le_one _ := by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact_mod_cast h
```

```lean
theorem coinRule_isStochastic {p q : ℝ≥0} (h : p + q = 1) : (coinRule p q h.le).IsStochastic
```

```lean
/-- A coin rule gives a history with `i` heads and `j` tails probability `pⁱ qʲ`. -/
theorem pathProb_coinRule (p q : ℝ≥0) (h : p + q ≤ 1) (x : List Bool) :
    (coinRule p q h).pathProb x = ((p ^ x.count true * q ^ x.count false : ℝ≥0) : ℝ≥0∞)
```

```lean
theorem pathProb_coinRule_ne_zero {p q : ℝ≥0} (h : p + q ≤ 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : List Bool) : (coinRule p q h).pathProb x ≠ 0
```

```lean
theorem cond_coinRule_true {p q : ℝ≥0} (h : p + q ≤ 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : List Bool) : cond (coinRule p q h).pathProb x [true] = p
```

```lean
theorem third_add : (3⁻¹ : ℝ≥0) + 2 / 3 = 1
```

```lean
theorem half_add : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1
```

```lean
theorem quarter_add : (4⁻¹ : ℝ≥0) + 2⁻¹ ≤ 1
```

```lean
/-- The thirder rule as a direct stream model: every witnessed coin shows heads with probability
`1/3`. It is the per-step normalisation of `leaky`; it is not the rule of a bridge on the
repeated incubator. -/
noncomputable def thirder : Kernel Bool := coinRule 3⁻¹ (2 / 3) third_add.le
```

```lean
/-- The global halfer rule: every witnessed coin shows heads with probability `1/2`. -/
noncomputable def halfer : Kernel Bool := coinRule 2⁻¹ 2⁻¹ half_add.le
```

```lean
/-- The address rule that halts when the address is empty: heads `1/4`, tails `1/2`, and with
probability `1/4` the stream ends. -/
noncomputable def leaky : Kernel Bool := coinRule 4⁻¹ 2⁻¹ quarter_add
```

```lean
theorem thirder_isStochastic : thirder.IsStochastic := coinRule_isStochastic third_add
```

```lean
theorem halfer_isStochastic : halfer.IsStochastic := coinRule_isStochastic half_add
```

```lean
theorem thirder_pathProb_ne_zero (x : List Bool) : thirder.pathProb x ≠ 0
```

```lean
theorem halfer_pathProb_ne_zero (x : List Bool) : halfer.pathProb x ≠ 0
```

```lean
theorem cond_thirder_true (x : List Bool) : cond thirder.pathProb x [true] = 3⁻¹
```

```lean
theorem cond_halfer_true (x : List Bool) : cond halfer.pathProb x [true] = 2⁻¹
```

```lean
/-- **The halting address rule loses `(3/4)ⁿ` to empty addresses.** It gives a history of `n` experiments
`(3/4)ⁿ` times the probability that its normalisation, the thirder rule, gives it. -/
theorem pathProb_leaky (x : List Bool) :
    leaky.pathProb x = ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ x.length * thirder.pathProb x
```

```lean
/-- The halting address rule gives every history `2^{-#heads}` times what the halfer rule
gives it. -/
theorem leaky_mul_eq_halfer (x : List Bool) :
    leaky.pathProb x * 2 ^ x.count true = halfer.pathProb x
```

```lean
/-- **In the repeated incubator the address rule never gains on the census rule.** The rule
that the repeated world yields for the address bridge is `leaky`, and it is below the halfer
rule on every history: no stream of witnessed coins moves weight from census to address. -/
theorem leaky_le_halfer (x : List Bool) : leaky.pathProb x ≤ halfer.pathProb x
```

```lean
/-- The incubator: a fair coin (`true` is heads); on heads one of the two candidate observers
exists, on tails both do; the survivor then sees the coin. -/
noncomputable def incubator : Experiment Bool Bool Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {true} else Finset.univ
  reveal w _ := w
```

```lean
theorem incubator_address_emit_true : incubator.addressBridge.emit true = 4⁻¹
```

```lean
theorem incubator_address_emit_false : incubator.addressBridge.emit false = 2⁻¹
```

```lean
theorem incubator_census_emit (b : Bool) : incubator.censusBridge.emit b = 2⁻¹
```

```lean
/-- The address rule of the incubator is the leaky rule `(1/4, 1/2)`. -/
theorem incubator_address_rule : incubator.addressBridge.rule = leaky
```

```lean
/-- The census rule of the incubator is the halfer rule. -/
theorem incubator_census_rule : incubator.censusBridge.rule = halfer
```

```lean
/-- The normalised address rule of the incubator is the thirder rule. -/
theorem incubator_address_normalizedRule : incubator.addressBridge.normalizedRule = thirder
```

```lean
theorem affinity_thirder_halfer_le (x : List Bool) :
    Kernel.affinity thirder halfer x ≤ 99 / 100
```

```lean
theorem tendsto_prod_const :
    Tendsto (fun n => ∏ _k ∈ Finset.range n, (99 / 100 : ℝ)) atTop (𝓝 0)
```

```lean
/-- **Streams sampled from the thirder model refute the halfer rule.** (The sampling measure is
a choice of bridge: no world is "a thirder world".) Along almost every stream of witnessed coins
generated by the thirder rule, the likelihood ratio of the halfer rule to the thirder rule tends
to `0`. -/
theorem ae_tendsto_halfer_div_thirder : ∀ᵐ z ∂thirder.law,
    Tendsto (fun n => halfer.pathProb (z.take n) / thirder.pathProb (z.take n)) atTop (𝓝 0)
```

```lean
/-- **Streams sampled from the halfer rule refute the thirder model.** -/
theorem ae_tendsto_thirder_div_halfer : ∀ᵐ z ∂halfer.law,
    Tendsto (fun n => thirder.pathProb (z.take n) / halfer.pathProb (z.take n)) atTop (𝓝 0)
```

```lean
/-- **Validation of the thirder rule by its own streams** (§1.4): with the thirder and the
halfer rule in the prior, almost every thirder stream eventually validates the thirder rule at
every level. -/
theorem ae_eventually_validates_thirder {a₀ a₁ : ℝ≥0∞} (ha₀ : a₀ ≠ 0) (ha : a₀ + a₁ ≤ 1) :
    ∀ᵐ z ∂thirder.law, ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≤ 1 → ∀ᶠ n in atTop,
      Validates (mixture (fun i : Bool => bif i then a₁ else a₀)
        (fun i => bif i then halfer.pathProb else thirder.pathProb)) thirder.pathProb
        (z.take n) ε
```

```lean
/-- **The exception keeps its prior share**, for the incubator rules: along streams sampled from the `thirder` model, with
the thirder rule, the halfer rule and any rule "thirder, except halfer on `S`" in the prior, the
posterior weight of the exception rule before any node of `S` is reached is eventually between
`a 2 / (a 0 + a 2 + a 1 * δ)` and `a 2 / (a 2 + a 0)`. -/
theorem ae_exception_posterior_thirder (a : Fin 3 → ℝ≥0∞) :
    ∀ᵐ z ∂thirder.law, ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ᶠ n in atTop, ∀ S : Set (List Bool),
      (∀ k < n, z.take k ∉ S) →
      a 2 / (a 0 + a 2 + a 1 * δ) ≤ posterior a
          ![thirder.pathProb, halfer.pathProb, (thirder.exceptOn halfer S).pathProb] 2
          (z.take n) ∧
        posterior a ![thirder.pathProb, halfer.pathProb, (thirder.exceptOn halfer S).pathProb] 2
          (z.take n) ≤ a 2 / (a 2 + a 0)
```

```lean
/-- The mixture of the thirder rule (weight `a`) and the halfer rule (weight `c`). -/
noncomputable def ruleMixture (a c : ℝ≥0∞) : List Bool → ℝ≥0∞ :=
  mixture (fun i : Bool => bif i then c else a)
    fun i => bif i then halfer.pathProb else thirder.pathProb
```

```lean
theorem isSemimeasure_rules (i : Bool) :
    IsSemimeasure ((fun i => bif i then halfer.pathProb else thirder.pathProb) i)
```

```lean
theorem ruleMixture_apply (a c : ℝ≥0∞) (x : List Bool) :
    ruleMixture a c x = a * thirder.pathProb x + c * halfer.pathProb x
```

```lean
/-- Every mixture of the two rules predicts heads with probability at least `1/3`. -/
theorem inv_three_le_cond_mixture (a c : ℝ≥0∞) {x : List Bool} (h0 : ruleMixture a c x ≠ 0)
    (htop : ruleMixture a c x ≠ ⊤) : 3⁻¹ ≤ cond (ruleMixture a c) x [true]
```

```lean
/-- Every mixture of the two rules predicts heads with probability at most `1/2`. -/
theorem cond_mixture_le_inv_two (a c : ℝ≥0∞) (x : List Bool) :
    cond (ruleMixture a c) x [true] ≤ 2⁻¹
```

```lean
/-- **Negative weights are excluded.** The one-shot toy model's mixture formula gave `3/5` at
weights `a = -1`, `c = 2`. Here the weights are in `ℝ≥0∞` and no mixture of the two rules
predicts heads with probability `3/5` after any history. -/
theorem cond_mixture_ne_three_fifths (a c : ℝ≥0∞) (x : List Bool) :
    cond (ruleMixture a c) x [true] ≠ 3 / 5
```

```lean
theorem ruleMixture_half (x : List Bool) :
    ruleMixture 2⁻¹ 2⁻¹ x = ((2⁻¹ * (3⁻¹ ^ x.count true * (2 / 3) ^ x.count false) +
      2⁻¹ * (2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false) : ℝ≥0) : ℝ≥0∞)
```

```lean
/-- **The history moves the weights of the rules.** After one witnessed head, the equal mixture
of the direct model `thirder` and the census rule `halfer` predicts heads with probability
`13/30`. -/
theorem cond_mixture_heads_after_heads : cond (ruleMixture 2⁻¹ 2⁻¹) [true] [true] = 13 / 30
```

```lean
/-- After one witnessed tail, the same mixture predicts heads with probability `17/42`. -/
theorem cond_mixture_heads_after_tails : cond (ruleMixture 2⁻¹ 2⁻¹) [false] [true] = 17 / 42
```

```lean
/-- Armstrong's description of Kosoy's model, taken relative to the direct model `thirder` (a
baseline that single-observer evidence does not establish): the thirder rule everywhere, except at time `m`, where the coin
is treated as a halfer would treat it. -/
noncomputable def hack (m : ℕ) : Kernel Bool := thirder.exceptAt halfer m
```

```lean
/-- The prior that mixes the thirder rule (weight `a₀`) and the hack at time `m` (weight `a₁`). -/
noncomputable def hackMixture (a₀ a₁ : ℝ≥0∞) (m : ℕ) : List Bool → ℝ≥0∞ :=
  mixture (fun i : Bool => bif i then a₁ else a₀)
    fun i => bif i then (hack m).pathProb else thirder.pathProb
```

```lean
/-- **The prediction at the one-shot event** is the prior-weighted average of `1/3` and `1/2`,
whatever the earlier history was. -/
theorem cond_hackMixture_true (a₀ a₁ : ℝ≥0∞) {m : ℕ} {x : List Bool} (hx : x.length = m) :
    cond (hackMixture a₀ a₁ m) x [true] = (a₀ * 3⁻¹ + a₁ * 2⁻¹) / (a₀ + a₁)
```

```lean
/-- **The thirder rule is validated when the hack is expensive.** A history that has not reached
the designated event validates the thirder rule at every level `ε ≥ a₁ / (a₀ + a₁)`. -/
theorem validates_thirder_of_hack {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1) (ha₀ : a₀ ≠ 0) {m : ℕ}
    {x : List Bool} (hx : x.length ≤ m) {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε1 : ε ≤ 1) :
    Validates (hackMixture a₀ a₁ m) thirder.pathProb x ε
```

```lean
/-- **…and then the hack is not.** At the designated event, if the hack's prior share
`a₁ / (a₀ + a₁)` is at most `ε < 1/7`, the history does not validate the hack at level `ε`. -/
theorem not_validates_hack {a₀ a₁ : ℝ≥0∞} (ha : a₀ + a₁ ≤ 1) (ha₀ : a₀ ≠ 0) {m : ℕ}
    {x : List Bool} (hx : x.length = m) {ε : ℝ≥0∞} (hε : a₁ / (a₀ + a₁) ≤ ε) (hε7 : ε < 7⁻¹) :
    ¬ Validates (hackMixture a₀ a₁ m) (hack m).pathProb x ε
```

```lean
/-- The halfer rule is the semimeasure of the machine that copies its fair-coin tape. -/
theorem halfer_pathProb_eq_M_copyMachine (x : List Bool) :
    halfer.pathProb x = M copyMachine x
```

```lean
/-- **A direct stream model inside Solomonoff's prior.** The explicit universal machine's `M` is
exactly `2^{-k}` times the halfer rule plus a semimeasure, for some code length `k`; so every
history validates the halfer rule for it at level `1 - 2^{-k} * halfer(h) / M(h)`. -/
theorem exists_universalMachine_eq_halfer_add :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M (universalMachine Bool) h = 2⁻¹ ^ k * halfer.pathProb h + ρ h) ∧
      ∀ h, Validates (M (universalMachine Bool)) halfer.pathProb h
        (1 - 2⁻¹ ^ k * halfer.pathProb h / M (universalMachine Bool) h)
```


## `SOA/Stream/Mixture.lean`

```lean
/-- The mixture `∑ a i * ν i` of the hypotheses `ν i` with prior weights `a i`. -/
noncomputable def mixture (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  ∑' i, a i * ν i h
```

```lean
/-- The posterior weight of hypothesis `i` after the history `h`. -/
noncomputable def posterior (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    ℝ≥0∞ :=
  a i * ν i h / mixture a ν h
```

```lean
/-- A mixture of semimeasures with weights of total mass at most `1` is a semimeasure. -/
theorem isSemimeasure_mixture (ha : ∑' i, a i ≤ 1) (hν : ∀ i, IsSemimeasure (ν i)) :
    IsSemimeasure (mixture a ν) where
  nil_le
```

```lean
/-- A mixture dominates each of its hypotheses, with the prior weight as the constant. -/
theorem mul_le_mixture (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    a i * ν i h ≤ mixture a ν h
```

```lean
theorem posterior_le_one (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    posterior a ν i h ≤ 1
```

```lean
/-- Posterior weights sum to `1`. -/
theorem tsum_posterior {h : List α} (h0 : mixture a ν h ≠ 0) (htop : mixture a ν h ≠ ⊤) :
    ∑' i, posterior a ν i h = 1
```

```lean
theorem posterior_mul_cond (hν : ∀ i, IsSemimeasure (ν i)) (i : ι) (h h' : List α) :
    posterior a ν i h * cond (ν i) h h' = a i * ν i (h ++ h') / mixture a ν h
```

```lean
/-- **Predictions of a mixture.** The predictive probability of a continuation is the average of
the hypotheses' predictions, weighted by their posterior weights after the history. -/
theorem cond_mixture (hν : ∀ i, IsSemimeasure (ν i)) (h h' : List α) :
    cond (mixture a ν) h h' = ∑' i, posterior a ν i h * cond (ν i) h h'
```

```lean
/-- **Bayes' rule for hypotheses.** -/
theorem posterior_append (hν : ∀ i, IsSemimeasure (ν i)) (i : ι) (h h' : List α)
    (htop : mixture a ν (h ++ h') ≠ ⊤) :
    posterior a ν i (h ++ h') * cond (mixture a ν) h h' =
      posterior a ν i h * cond (ν i) h h'
```

```lean
/-- **Posterior odds are prior odds times the likelihood ratio.** -/
theorem posterior_div_posterior (i j : ι) {h : List α} (h0 : mixture a ν h ≠ 0)
    (htop : mixture a ν h ≠ ⊤) :
    posterior a ν i h / posterior a ν j h = a i * ν i h / (a j * ν j h)
```

```lean
/-- A hypothesis `x` whose likelihood on `h` equals that of a rival `g` has posterior weight at
most its prior share `a x / (a x + a g)` against that rival, whatever else is in the mixture. No
history on which the two agree can raise it. -/
theorem posterior_le_of_eq {x g : ι} (hxg : x ≠ g) {h : List α} (heq : ν x h = ν g h)
    (h0 : ν g h ≠ 0) (htop : ν g h ≠ ⊤) : posterior a ν x h ≤ a x / (a x + a g)
```

```lean
/-- A mixture's prediction is at most the largest prediction among its hypotheses. -/
theorem cond_mixture_le (hν : ∀ i, IsSemimeasure (ν i)) {h h' : List α} {c : ℝ≥0∞}
    (hc : ∀ i, cond (ν i) h h' ≤ c) : cond (mixture a ν) h h' ≤ c
```

```lean
/-- A mixture's prediction is at least the smallest prediction among the hypotheses that the
history has not refuted. -/
theorem le_cond_mixture (hν : ∀ i, IsSemimeasure (ν i)) {h h' : List α} {c : ℝ≥0∞}
    (h0 : mixture a ν h ≠ 0) (htop : mixture a ν h ≠ ⊤)
    (hc : ∀ i, a i * ν i h ≠ 0 → c ≤ cond (ν i) h h') : c ≤ cond (mixture a ν) h h'
```

```lean
/-- The part of `M U h` that does not come from tapes beginning with one of the codes `w i`. -/
noncomputable def residual (U : MonoMachine β) (w : ι → List Bool) (h : List β) : ℝ≥0∞ :=
  tapeMeasure (Produces U h \ ⋃ i, {ω : Tape | ω.take (w i).length = w i})
```

```lean
/-- The residual is a semimeasure. -/
theorem isSemimeasure_residual [Countable ι] (U : MonoMachine β) (w : ι → List Bool) :
    IsSemimeasure (residual U w) where
  nil_le := prob_le_one
  superadditive h s
```

```lean
/-- The tapes that begin with a code `w` after which `U` simulates `T`, and on which `U` produces
`h`, have probability `2^{-|w|} * M T h`. -/
theorem tapeMeasure_produces_inter_code {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) (h : List β) :
    tapeMeasure (Produces U h ∩ {ω : Tape | ω.take w.length = w}) = 2⁻¹ ^ w.length * M T h
```

```lean
/-- **`M U` is a mixture.** If `U` simulates the machines `T i` after pairwise incomparable codes
`w i`, then `M U` is exactly the mixture of the `M (T i)` with weights `2^{-|w i|}`, plus a
semimeasure residual (`isSemimeasure_residual`). -/
theorem M_eq_tsum_add_residual [Countable ι] {U : MonoMachine β} {T : ι → MonoMachine β}
    {w : ι → List Bool} (hw : ∀ i j, i ≠ j → ¬ w i <+: w j)
    (hs : ∀ i, Simulates U (T i) (w i)) (h : List β) :
    M U h = ∑' i, 2⁻¹ ^ (w i).length * M (T i) h + residual U w h
```

```lean
/-- **Kraft's inequality for codes of machines**: the weights `2^{-|w i|}` of pairwise incomparable
codes sum to at most `1`, and the residual carries the rest of the prior mass. -/
theorem tsum_code_weight_add_residual_nil [Countable ι] {U : MonoMachine β}
    {T : ι → MonoMachine β} {w : ι → List Bool} (hw : ∀ i j, i ≠ j → ¬ w i <+: w j)
    (hs : ∀ i, Simulates U (T i) (w i)) :
    ∑' i, (2⁻¹ : ℝ≥0∞) ^ (w i).length + residual U w [] = 1
```

```lean
/-- The switch machine with one switch bit simulates its second machine after the bit `true`. -/
theorem switch_one_simulates_true (U D : MonoMachine β) : Simulates (switch 1 U D) D [true]
```

```lean
/-- A universal machine simulates any two machines after incomparable codes. -/
theorem _root_.SOA.Solomonoff.Universal.exists_incomparable_codes {U : MonoMachine β}
    (hU : Universal U) (T₁ T₂ : MonoMachine β) :
    ∃ w₁ w₂ : List Bool, ¬ w₁ <+: w₂ ∧ ¬ w₂ <+: w₁ ∧ Simulates U T₁ w₁ ∧ Simulates U T₂ w₂
```

```lean
/-- **Every pair of machine hypotheses sits inside a universal `M` as a mixture.** For a
universal `U` and machines `T₁`, `T₂` there are code lengths `k₁`, `k₂` and a semimeasure `ρ`
with `M U = 2^{-k₁} * M T₁ + 2^{-k₂} * M T₂ + ρ`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_add_add {U : MonoMachine β}
    (hU : Universal U) (T₁ T₂ : MonoMachine β) :
    ∃ (k₁ k₂ : ℕ) (ρ : List β → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k₁ * M T₁ h + 2⁻¹ ^ k₂ * M T₂ h + ρ h
```

```lean
/-- One machine: `M U = 2^{-|w|} * M T + ρ` with `ρ` a semimeasure, whenever `U` simulates `T`
after `w`. Dominance (`Simulates.dominates`) is the inequality obtained by dropping `ρ`. -/
theorem _root_.SOA.Solomonoff.Simulates.M_eq_add_residual {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) (h : List β) :
    M U h = 2⁻¹ ^ w.length * M T h + residual U (fun _ : Unit => w) h
```

```lean
/-- **Lower semicomputable hypotheses sit inside a universal `M`** (by Levin's theorem). Every
lower semicomputable binary semimeasure `φ` with `φ [] = 1` (the readout of a computable world
sampler, or a direct stream model) is a component of `M U`: `M U = 2^{-k} * φ + ρ` for a
semimeasure `ρ`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_add_of_lowerSemicomputable
    {U : MonoMachine Bool} (hU : Universal U) {φ : List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable φ) (hnil : φ [] = 1)
    (hsub : ∀ x, φ (x ++ [false]) + φ (x ++ [true]) ≤ φ x) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧ ∀ h, M U h = 2⁻¹ ^ k * φ h + ρ h
```


## `SOA/Stream/Semimeasure.lean`

```lean
/-- A semimeasure on finite streams over `α`: the empty history has probability at most `1`, and
the one-symbol continuations of `h` have total probability at most that of `h`. -/
structure IsSemimeasure (ν : List α → ℝ≥0∞) : Prop where
  /-- The empty history has probability at most `1`. -/
  nil_le : ν [] ≤ 1
  /-- The one-symbol continuations of a history have total probability at most its own. -/
  superadditive : ∀ (h : List α) (s : Finset α), ∑ a ∈ s, ν (h ++ [a]) ≤ ν h
```

```lean
/-- A probability measure on streams over a finite alphabet, given by its values on finite
histories. -/
structure IsMeasure [Fintype α] (μ : List α → ℝ≥0∞) : Prop where
  /-- The empty history has probability `1`. -/
  nil : μ [] = 1
  /-- The one-symbol continuations of a history have exactly its probability in total. -/
  additive : ∀ h : List α, ∑ a, μ (h ++ [a]) = μ h
```

```lean
/-- Armstrong's conditional probability `P(h' | h) = P(h ++ h') / P(h)` of the continuation `h'`
after the history `h`. -/
noncomputable def cond (ν : List α → ℝ≥0∞) (h h' : List α) : ℝ≥0∞ := ν (h ++ h') / ν h
```

```lean
theorem append_singleton_le (hν : IsSemimeasure ν) (h : List α) (a : α) : ν (h ++ [a]) ≤ ν h
```

```lean
/-- Longer histories are less probable. -/
theorem append_le (hν : IsSemimeasure ν) (h h' : List α) : ν (h ++ h') ≤ ν h
```

```lean
theorem le_one (hν : IsSemimeasure ν) (h : List α) : ν h ≤ 1
```

```lean
theorem ne_top (hν : IsSemimeasure ν) (h : List α) : ν h ≠ ⊤
```

```lean
theorem append_eq_zero (hν : IsSemimeasure ν) {h : List α} (h0 : ν h = 0) (h' : List α) :
    ν (h ++ h') = 0
```

```lean
/-- Conditioning a semimeasure on a history gives a semimeasure on the continuations. -/
protected theorem cond (hν : IsSemimeasure ν) (h : List α) : IsSemimeasure (cond ν h) where
  nil_le
```

```lean
/-- A scalar multiple `c * ν` with `c ≤ 1` is a semimeasure. -/
theorem const_mul (hν : IsSemimeasure ν) {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsSemimeasure fun h => c * ν h where
  nil_le := (mul_le_mul' hc hν.nil_le).trans (by simp)
  superadditive h s
```

```lean
theorem IsMeasure.isSemimeasure [Fintype α] {μ : List α → ℝ≥0∞} (hμ : IsMeasure μ) :
    IsSemimeasure μ where
  nil_le := hμ.nil.le
  superadditive h s := (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (hμ.additive h).le
```

```lean
theorem cond_nil (ν : List α → ℝ≥0∞) {h : List α} (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    cond ν h [] = 1
```

```lean
theorem cond_le_one {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (h h' : List α) :
    cond ν h h' ≤ 1
```

```lean
/-- The chain rule `P(h' h'' | h) = P(h' | h) * P(h'' | h h')`. -/
theorem cond_append {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (h h' h'' : List α) :
    cond ν h (h' ++ h'') = cond ν h h' * cond ν (h ++ h') h''
```

```lean
/-- Reweighting by a conditional probability moves the weight to the longer history. -/
theorem mul_div_mul_cond {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (c m : ℝ≥0∞)
    (h h' : List α) : c * ν h / m * cond ν h h' = c * ν (h ++ h') / m
```

```lean
/-- Solomonoff's `M U` is a semimeasure on streams. -/
theorem isSemimeasure_M (U : MonoMachine β) : IsSemimeasure (M U) where
  nil_le := (M_nil U).le
  superadditive := sum_M_append_singleton_le U
```

```lean
/-- `cond (M U)` is the predictive probability `SOA.Solomonoff.cond U`. -/
theorem cond_M (U : MonoMachine β) (h h' : List β) : cond (M U) h h' = Solomonoff.cond U h h'
```

```lean
/-- A sub-probability kernel on the prefix tree of streams: at every history `h`, a distribution
on the next symbol of total mass at most `1`. The missing mass is the probability that the
stream ends at `h`. -/
structure Kernel (α : Type*) [Fintype α] where
  /-- The probability that `a` follows the history `h`. -/
  toFun : List α → α → ℝ≥0∞
  /-- The next-symbol probabilities at every history have total mass at most `1`. -/
  sum_le_one : ∀ h, ∑ a, toFun h a ≤ 1
```

```lean
theorem ext {κ κ' : Kernel α} (h : ∀ x a, κ x a = κ' x a) : κ = κ'
```

```lean
theorem apply_le_one (κ : Kernel α) (h : List α) (a : α) : κ h a ≤ 1
```

```lean
theorem apply_ne_top (κ : Kernel α) (h : List α) (a : α) : κ h a ≠ ⊤
```

```lean
/-- A kernel is *stochastic* when no mass is lost: the stream never ends. -/
def IsStochastic (κ : Kernel α) : Prop := ∀ h, ∑ a, κ h a = 1
```

```lean
/-- The probability that the kernel, started after the history `pre`, next produces `t`. -/
noncomputable def pathProbFrom (κ : Kernel α) : List α → List α → ℝ≥0∞
  | _, [] => 1
  | pre, a :: t => κ pre a * pathProbFrom κ (pre ++ [a]) t
```

```lean
/-- The semimeasure generated by a kernel: `pathProb κ [a₁, …, aₙ] = ∏ κ [a₁, …, aᵢ₋₁] aᵢ`. -/
noncomputable def pathProb (κ : Kernel α) (h : List α) : ℝ≥0∞ := pathProbFrom κ [] h
```

```lean
theorem pathProbFrom_nil (κ : Kernel α) (pre : List α) : pathProbFrom κ pre [] = 1 := rfl
```

```lean
theorem pathProbFrom_cons (κ : Kernel α) (pre : List α) (a : α) (t : List α) :
    pathProbFrom κ pre (a :: t) = κ pre a * pathProbFrom κ (pre ++ [a]) t := rfl
```

```lean
theorem pathProbFrom_append (κ : Kernel α) (pre s t : List α) :
    pathProbFrom κ pre (s ++ t) = pathProbFrom κ pre s * pathProbFrom κ (pre ++ s) t
```

```lean
theorem pathProb_nil (κ : Kernel α) : pathProb κ [] = 1 := rfl
```

```lean
theorem pathProb_append (κ : Kernel α) (h h' : List α) :
    pathProb κ (h ++ h') = pathProb κ h * pathProbFrom κ h h'
```

```lean
theorem pathProb_append_singleton (κ : Kernel α) (h : List α) (a : α) :
    pathProb κ (h ++ [a]) = pathProb κ h * κ h a
```

```lean
/-- The semimeasure of a kernel is a semimeasure. -/
theorem isSemimeasure_pathProb (κ : Kernel α) : IsSemimeasure κ.pathProb where
  nil_le := le_rfl
  superadditive h s
```

```lean
theorem pathProb_ne_top (κ : Kernel α) (h : List α) : κ.pathProb h ≠ ⊤
```

```lean
/-- The semimeasure of a stochastic kernel is a measure. -/
theorem isMeasure_pathProb {κ : Kernel α} (hκ : κ.IsStochastic) : IsMeasure κ.pathProb where
  nil := rfl
  additive h
```

```lean
/-- Conditional probabilities of the generated semimeasure are the kernel's own path
probabilities. -/
theorem cond_pathProb (κ : Kernel α) {h : List α} (h0 : κ.pathProb h ≠ 0) (h' : List α) :
    cond κ.pathProb h h' = pathProbFrom κ h h'
```

```lean
/-- The next-symbol prediction of the generated semimeasure is the kernel. -/
theorem cond_pathProb_singleton (κ : Kernel α) {h : List α} (h0 : κ.pathProb h ≠ 0) (a : α) :
    cond κ.pathProb h [a] = κ h a
```

```lean
/-- Path probabilities depend only on the kernel at the nodes on the path. -/
theorem pathProbFrom_congr {κ κ' : Kernel α} {pre t : List α}
    (h : ∀ s a, s ++ [a] <+: t → κ (pre ++ s) a = κ' (pre ++ s) a) :
    pathProbFrom κ pre t = pathProbFrom κ' pre t
```

```lean
theorem pathProb_congr {κ κ' : Kernel α} {h : List α}
    (hκ : ∀ s a, s ++ [a] <+: h → κ s a = κ' s a) : κ.pathProb h = κ'.pathProb h
```

```lean
/-- The kernel of one-step conditional probabilities of a semimeasure. -/
noncomputable def ofSemimeasure (ν : List α → ℝ≥0∞) (hν : IsSemimeasure ν) : Kernel α where
  toFun h a := cond ν h [a]
  sum_le_one h := by
    have := (hν.cond h).superadditive [] Finset.univ
    exact this.trans (hν.cond h).nil_le
```

```lean
/-- A semimeasure with `ν [] = 1` is generated by its own one-step conditional probabilities. -/
theorem pathProb_ofSemimeasure {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (hnil : ν [] = 1)
    (h : List α) : (ofSemimeasure ν hν).pathProb h = ν h
```


## `SOA/Stream/UniversalBridge.lean`

```lean
theorem (`SOA.Solomonoff.Levin`) is proved
for bits only.
```

```lean
theorem about `M U`. This file has a
two-bridge family indexed by `(bridge bit, event time)` and, for each prefix machine `V` on
those indices, one decomposition of `M U`. The weights and odds below belong to that
decomposition: they change with `V`, from `⊤` to `0`
(`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero`; these two examples
are degenerate, one component having weight `0`, and no example with two different finite odds
is formalised). The label
`(false, m)` or `(true, m)` is not a description of a bridge, so `V.KP` of it is not a bridge
complexity. What item 1 needs: a family over encoded bridge tables (a `Primcodable` type of
rational bridges of `G`, so that `KP` is the complexity of the bridge itself), and a weight
that does not depend on the decomposition (`componentWeight`) with bounds on both sides.
```

```lean
/-- `x : ℝ≥0∞` is a nonnegative rational number. -/
def IsRat (x : ℝ≥0∞) : Prop := ∃ r : ℚ≥0, x = ((r : ℝ≥0) : ℝ≥0∞)
```

```lean
theorem zero : IsRat 0 := ⟨0, by simp⟩
```

```lean
theorem add (hx : IsRat x) (hy : IsRat y) : IsRat (x + y)
```

```lean
theorem mul (hx : IsRat x) (hy : IsRat y) : IsRat (x * y)
```

```lean
theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i)
```

```lean
theorem inv_natCast {n : ℕ} (hn : n ≠ 0) : IsRat ((n : ℝ≥0∞)⁻¹)
```

```lean
/-- A rational number is a fraction of natural numbers. -/
theorem exists_natCast_div (hx : IsRat x) : ∃ n d : ℕ, x = (n : ℝ≥0∞) / d
```

```lean
/-- **A computable rational stream rule is the semimeasure of a monotone machine** (Levin's
theorem; binary alphabet). -/
theorem Kernel.IsComputable.exists_monoMachine_M_eq {κ : Kernel Bool} (hκ : κ.IsComputable) :
    ∃ T : MonoMachine Bool, M T = κ.pathProb
```

```lean
/-- **A computable rational stream rule sits inside every universal `M`** with the weight
`2^{-k}` of a code, the rest being a semimeasure (binary alphabet). -/
theorem Kernel.IsComputable.exists_M_eq_add {κ : Kernel Bool} (hκ : κ.IsComputable)
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * κ.pathProb h + ρ h
```

```lean
/-- **Two computable rules inside a universal `M`, with frozen odds.** For a universal `U` and
computable rational kernels `κ₀`, `κ₁` on bits there are code lengths `k₀`, `k₁` and a
semimeasure `ρ` with `M U = 2^{-k₀} * κ₀ + 2^{-k₁} * κ₁ + ρ`; and on every history to which the
two rules give the same nonzero probability, their posterior shares of `M U` are in the ratio
`2^{-k₀} / 2^{-k₁}` of the code weights, and the share of `κ₀` is at most
`2^{-k₀} / (2^{-k₀} + 2^{-k₁})`. The codes are the ones the universal machine provides; other
programs for the same rules are part of `ρ`. -/
theorem Kernel.IsComputable.exists_frozen_odds {κ₀ κ₁ : Kernel Bool} (h₀ : κ₀.IsComputable)
    (h₁ : κ₁.IsComputable) {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k₀ k₁ : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h = 2⁻¹ ^ k₀ * κ₀.pathProb h + 2⁻¹ ^ k₁ * κ₁.pathProb h + ρ h) ∧
      ∀ h, κ₀.pathProb h = κ₁.pathProb h → κ₁.pathProb h ≠ 0 →
        share (M U) κ₀.pathProb (2⁻¹ ^ k₀) h / share (M U) κ₁.pathProb (2⁻¹ ^ k₁) h =
            2⁻¹ ^ k₀ / 2⁻¹ ^ k₁ ∧
          share (M U) κ₀.pathProb (2⁻¹ ^ k₀) h ≤ 2⁻¹ ^ k₀ / (2⁻¹ ^ k₀ + 2⁻¹ ^ k₁)
```

```lean
/-- **Every computable kernel is validated by some universal machine**, after any history it
allows and at a level at most any given `ε ≠ 0` (`exists_universal_validates`, the switch
construction). No experiment and no bridge is involved. -/
theorem Kernel.IsComputable.exists_universal_validates {κ : Kernel Bool} (hκ : κ.IsComputable)
    {x : List Bool} (hx : κ.pathProb x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine Bool, Universal U ∧ ∃ ε₀ ≤ ε, Validates (M U) κ.pathProb x ε₀
```

```lean
/-- An experiment with rational prior probabilities. -/
def IsRational (E : Experiment W O α) : Prop := ∀ w, IsRat (E.prior w)
```

```lean
/-- A bridge with rational selection weights. As the worlds and observers are finitely many,
such a bridge is a finite table of rationals: a computable bridge. -/
def Bridge.IsRational (b : E.Bridge) : Prop := ∀ w o, IsRat (b.sel w o)
```

```lean
theorem Bridge.isRat_emit [DecidableEq α] (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) (a : α) : IsRat (b.emit a)
```

```lean
/-- The address bridge is rational. -/
theorem isRational_addressBridge [DecidableEq O] (E : Experiment W O α) :
    E.addressBridge.IsRational := fun w o => by
  simp only [addressBridge]
  split_ifs
  · have : Nonempty O := ⟨o⟩
    exact IsRat.inv_natCast Fintype.card_ne_zero
  · exact IsRat.zero
```

```lean
/-- The census bridge is rational. -/
theorem isRational_censusBridge [DecidableEq O] (E : Experiment W O α) :
    E.censusBridge.IsRational := fun w o => by
  simp only [censusBridge]
  split_ifs with h
  · exact IsRat.inv_natCast (Finset.card_pos.2 ⟨o, h⟩).ne'
  · exact IsRat.zero
```

```lean
/-- **The rule of a rational bridge on a rational experiment is a computable kernel.** -/
theorem Bridge.isComputable_rule (hE : E.IsRational) {b : E.Bridge} (hb : b.IsRational) :
    b.rule.IsComputable
```

```lean
/-- **Problems inside `M`.** The stream rule of a rational bridge on a rational experiment with
binary outcomes is the semimeasure of a monotone machine. -/
theorem Bridge.exists_monoMachine_M_eq {E : Experiment W O Bool} (hE : E.IsRational)
    {b : E.Bridge} (hb : b.IsRational) : ∃ T : MonoMachine Bool, M T = b.rule.pathProb
```

```lean
/-- The same machine gives every history `x` of `n` outcomes the probability that the `n`-fold
world, with the bridge applied at every stage, shows `x`. -/
theorem Bridge.exists_monoMachine_M_ofFn_eq {E : Experiment W O Bool} (hE : E.IsRational)
    {b : E.Bridge} (hb : b.IsRational) :
    ∃ T : MonoMachine Bool, ∀ (n : ℕ) (x : Fin n → Bool), M T (List.ofFn x) = (b.pow n).emit x
```

```lean
/-- **Problems inside a universal `M`.** For a universal `U`, the stream rule of a rational
bridge on a rational experiment with binary outcomes is a component of `M U`, with the weight
`2^{-k}` of a code: `M U = 2^{-k} * rule + ρ` for a semimeasure `ρ`. -/
theorem Bridge.exists_M_eq_add {E : Experiment W O Bool} (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * b.rule.pathProb h + ρ h
```

```lean
/-- Up to the event, the rule gives a history the probability of the filters. -/
theorem pathProb_filterThenEvent (b : G.Bridge) (hx : x.length ≤ m) :
    (filterThenEvent F b m).pathProb x = F.addressBridge.rule.pathProb x
```

```lean
/-- At the event, the outcome `o` has the probability that the bridge gives it. -/
theorem pathProb_filterThenEvent_append_singleton (b : G.Bridge) (hx : x.length = m) (o : α) :
    (filterThenEvent F b m).pathProb (x ++ [o]) = F.addressBridge.rule.pathProb x * b.emit o
```

```lean
/-- The prediction of the rule at the event is the bridge's. -/
theorem cond_filterThenEvent (b : G.Bridge) (hx : x.length = m)
    (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α) :
    cond (filterThenEvent F b m).pathProb x [o] = b.emit o
```

```lean
/-- **Frozen odds.** In a semimeasure that contains the `b₀`-version with weight `a₀` and the
`b₁`-version with weight `a₁`, after any history of at most `m` filters the posterior shares of
the two are in the ratio `a₀ / a₁`. -/
theorem share_filterThenEvent_div
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (htop : ν x ≠ ⊤) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ x /
      share ν (filterThenEvent F b₁ m).pathProb a₁ x = a₀ / a₁
```

```lean
/-- **Neither version gains on the other.** After any history of at most `m` filters, the
posterior share of the `b₀`-version is at most its prior share `a₀ / (a₀ + a₁)` of the two. -/
theorem share_filterThenEvent_le
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ x ≤ a₀ / (a₀ + a₁)
```

```lean
/-- **The level certified by one version is at least the prior share of the other.** The
validation level `1 - share` that the `b₀`-component certifies (`validates_share`) is at least
`a₁ / (a₀ + a₁)` on every history of at most `m` filters. -/
theorem le_one_sub_share_filterThenEvent
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length ≤ m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) :
    a₁ / (a₀ + a₁) ≤ 1 - share ν (filterThenEvent F b₀ m).pathProb a₀ x
```

```lean
/-- **The prediction at the event.** In a semimeasure that contains the two versions, the
predicted probability of the outcome `o` of the event is the share-weighted sum of the two
bridges' probabilities of `o`, plus the part of the remainder. The remainder term
`ρ (x ++ [o]) / ν x` is not controlled: the two shares can be arbitrarily small, and then it
carries almost all of the prediction. -/
theorem cond_filterThenEvent_eq
    (hν : ∀ h, ν h = a₀ * (filterThenEvent F b₀ m).pathProb h +
      a₁ * (filterThenEvent F b₁ m).pathProb h + ρ h)
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α) :
    cond ν x [o] = share ν (filterThenEvent F b₀ m).pathProb a₀ x * b₀.emit o +
      share ν (filterThenEvent F b₁ m).pathProb a₁ x * b₁.emit o + ρ (x ++ [o]) / ν x
```

```lean
/-- **After the event the odds have moved.** Once the outcome `o` of the event has been seen,
the posterior shares of the two versions are in the ratio `a₀ * b₀.emit o / (a₁ * b₁.emit o)`. -/
theorem share_filterThenEvent_div_append
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) (o : α)
    (hν0 : ν (x ++ [o]) ≠ 0) (htop : ν (x ++ [o]) ≠ ⊤) :
    share ν (filterThenEvent F b₀ m).pathProb a₀ (x ++ [o]) /
      share ν (filterThenEvent F b₁ m).pathProb a₁ (x ++ [o]) =
        a₀ * b₀.emit o / (a₁ * b₁.emit o)
```

```lean
/-- The hypotheses of Armstrong's situation for all event times: existence filters `F`, and at
time `p.2` the bridge `b₀` (`p.1 = false`) or `b₁` (`p.1 = true`) on the experiment `G`. -/
noncomputable def eventFamily (b₀ b₁ : G.Bridge) (p : Bool × ℕ) : Kernel Bool :=
  filterThenEvent F (bif p.1 then b₁ else b₀) p.2
```

```lean
/-- For rational experiments and bridges the hypotheses are a uniformly computable family. -/
theorem isComputableFamily_eventFamily (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    Kernel.IsComputableFamily (eventFamily F b₀ b₁)
```

```lean
/-- **Armstrong's situation inside a universal `M`: one decomposition.** The weights are those
of the decomposition that `V` produces, not weights of the hypotheses in `M U`. Let `U` be a
universal monotone machine on
bits, `F` a rational single-observer filter, `b₀`, `b₁` rational bridges on a rational
experiment `G`, and `V` any prefix machine on the indices `(bridge, event time)`. There is one
constant `k` such that for every event time `m`

  `M U = 2^{-k} 2^{-V.KP (false, m)} * φ₀ + 2^{-k} 2^{-V.KP (true, m)} * φ₁ + ρ`,

where `φ₀`, `φ₁` are the `b₀`- and the `b₁`-version of "filters, then the event at time `m`"
and `ρ` is a semimeasure. -/
theorem exists_M_eq_filterThenEvent_add {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      ∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h
```

```lean
/-- **The weights of the decomposition are lower bounds for the component weights.** With the
hypotheses of `exists_M_eq_filterThenEvent_add`, for every event time `m` the weights
`2^{-k} 2^{-V.KP (false, m)}` and `2^{-k} 2^{-V.KP (true, m)}` are at most
`componentWeight (M U)` of the `b₀`- and of the `b₁`-version (`le_componentWeight`, with the
other version added to the remainder). No upper bound on the component weights is proved. -/
theorem exists_weight_le_componentWeight {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ,
      2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) ≤
        componentWeight (M U) (filterThenEvent F b₀ m).pathProb ∧
      2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) ≤
        componentWeight (M U) (filterThenEvent F b₁ m).pathProb
```

```lean
/-- **Frozen odds and the prediction at the event, for one decomposition of `M U`.** The weights
and the odds are those of the decomposition that `V` produces; `V` is any prefix machine, and
another `V` gives other odds for the same `U`, hypotheses and history
(`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero`). With the hypotheses of
`exists_M_eq_filterThenEvent_add` there is one constant `k` such that for every event time `m`
the `b₀`-version `φ₀` and the `b₁`-version `φ₁` are components of `M U` with the weights
`a₀ = 2^{-k} 2^{-V.KP (false, m)}` and `a₁ = 2^{-k} 2^{-V.KP (true, m)}`, the rest `ρ` being a
semimeasure, and

* after every history `x` of at most `m` filters that the filters allow, the shares of these
  two components are in the ratio `2^{-V.KP (false, m)} / 2^{-V.KP (true, m)}`, whatever `x` is;
* at the event (`x` of length `m`), `M U` predicts the outcome `o` with probability
  `share₀ * b₀.emit o + share₁ * b₁.emit o + ρ (x ++ [o]) / M U x`, where the last term is not
  controlled. -/
theorem exists_filterThenEvent_frozen_odds {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) (hF : F.IsRational) (hG : G.IsRational) {b₀ b₁ : G.Bridge}
    (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h) ∧
      (∀ x : List Bool, x.length ≤ m → F.addressBridge.rule.pathProb x ≠ 0 →
        share (M U) (filterThenEvent F b₀ m).pathProb
            (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x /
          share (M U) (filterThenEvent F b₁ m).pathProb
            (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x =
          twoPowNeg (V.KP (false, m)) / twoPowNeg (V.KP (true, m))) ∧
      ∀ x : List Bool, x.length = m → F.addressBridge.rule.pathProb x ≠ 0 → ∀ o : Bool,
        cond (M U) x [o] =
          share (M U) (filterThenEvent F b₀ m).pathProb
              (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x * b₀.emit o +
            share (M U) (filterThenEvent F b₁ m).pathProb
              (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x * b₁.emit o +
            ρ (x ++ [o]) / M U x
```

```lean
/-- **Prefix complexity is invariant under flipping a Boolean label.** For an optimal prefix
machine `V` on `Bool × ℕ`, the computable bijection `(s, m) ↦ (!s, m)` changes `2^{-V.KP}` by at
most a constant factor `2 ^ c` (coding theorem, `PrefixMachine.Optimal.le_twoPowNeg_KP`). The
constant depends on `V` only. This is a fact about labels: `V.KP (s, m)` is the complexity of
the pair `(s, m)`, not of a bridge. -/
theorem _root_.SOA.Solomonoff.PrefixMachine.Optimal.twoPowNeg_KP_flip_le
    {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ (s : Bool) (m : ℕ),
      twoPowNeg (V.KP (!s, m)) ≤ 2 ^ c * twoPowNeg (V.KP (s, m))
```

```lean
/-- **A bound on the certificate of one decomposition.** Let `V` be optimal and let `c` be a
constant of label-flip invariance for `V` (`PrefixMachine.Optimal.twoPowNeg_KP_flip_le`; it is
a function of `V` only, fixed before `U`). In the decomposition of
`exists_M_eq_filterThenEvent_add`, after every history `x` of at most `m` filters that the
filters allow, the level `1 - share` that either component certifies through `validates_share`
is at least `1 / (1 + 2 ^ c)`.

This bounds that certificate and nothing else. It does not bound the level at which `M U`
validates a version: for every `ε ≠ 0` some universal `U` validates the census version at a
level at most `ε` while this bound holds for the same `U` and history
(`exists_universal_validates_filterThenEvent`). -/
theorem exists_filterThenEvent_one_sub_share_ge {U : MonoMachine Bool} (hU : Universal U)
    {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) {c : ℕ}
    (hc : ∀ (s : Bool) (m : ℕ), twoPowNeg (V.KP (!s, m)) ≤ 2 ^ c * twoPowNeg (V.KP (s, m)))
    (hF : F.IsRational) (hG : G.IsRational)
    {b₀ b₁ : G.Bridge} (h₀ : b₀.IsRational) (h₁ : b₁.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) * (filterThenEvent F b₀ m).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) * (filterThenEvent F b₁ m).pathProb h + ρ h) ∧
      ∀ x : List Bool, x.length ≤ m → F.addressBridge.rule.pathProb x ≠ 0 →
        (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ 1 - share (M U) (filterThenEvent F b₀ m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) x ∧
        (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ 1 - share (M U) (filterThenEvent F b₁ m).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) x
```

```lean
/-- **The generic switch result, applied at the event.** This is
`Kernel.IsComputable.exists_universal_validates` for the `b`-version, together with
`Validates.one_sub_mul_le_add`, which holds for every `ν`; nothing specific to experiments or
bridges enters, and the machine depends on `b`, `m`, `x` and `ε`. Let `b` be a rational bridge
and `x` a history of `m` filters that the filters allow. For every `ε ≠ 0` some universal
machine validates the `b`-version after `x` at a level `ε₀ ≤ ε`; and then, if `x` validates the
`b'`-version of any other bridge at a level `ε'`, the two bridges' probabilities of every
outcome `o` of the event satisfy both
`(1 - ε₀) * b.emit o ≤ (1 - ε') * b'.emit o + ε'` and
`(1 - ε') * b'.emit o ≤ (1 - ε₀) * b.emit o + ε₀`. -/
theorem exists_universal_validates_filterThenEvent (hF : F.IsRational) (hG : G.IsRational)
    {b : G.Bridge} (hb : b.IsRational) (b' : G.Bridge) {m : ℕ} {x : List Bool}
    (hx : x.length = m) (h0 : F.addressBridge.rule.pathProb x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine Bool, Universal U ∧ ∃ ε₀ ≤ ε,
      Validates (M U) (filterThenEvent F b m).pathProb x ε₀ ∧
      ∀ (ε' : ℝ≥0∞) (o : Bool), Validates (M U) (filterThenEvent F b' m).pathProb x ε' →
        (1 - ε₀) * b.emit o ≤ (1 - ε') * b'.emit o + ε' ∧
        (1 - ε') * b'.emit o ≤ (1 - ε₀) * b.emit o + ε₀
```

```lean
/-- A single-observer existence filter: a fair coin; the one candidate observer exists on heads
only, and then sees `true` ("I am still here"). -/
noncomputable def survival : Experiment Bool Unit Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {()} else ∅
  reveal _ _ := true
```

```lean
theorem isRat_inv_two : IsRat 2⁻¹
```

```lean
theorem survival_isRational : survival.IsRational := fun _ => isRat_inv_two
```

```lean
theorem incubator_isRational : incubator.IsRational := fun _ => isRat_inv_two
```

```lean
theorem survival_address_emit_true : survival.addressBridge.emit true = 2⁻¹
```

```lean
/-- A history of `m` survivals has probability `2^{-m}` under the filter. -/
theorem survival_pathProb_replicate (m : ℕ) :
    survival.addressBridge.rule.pathProb (List.replicate m true) = 2⁻¹ ^ m
```

```lean
theorem not_seven_sixteenths_le :
    ¬ ((1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ 4⁻¹ + 8⁻¹)
```

```lean
/-- **No prior validates two models with predictions `1/2` and `1/4`, both at levels up to
`1/8`.** This holds for every `ν`: nothing about universal machines, observers or bridges is
used. It is the machine-independent half of the two instances below. -/
theorem not_validates_half_and_quarter {ν φ φ' : List Bool → ℝ≥0∞} {x h' : List Bool}
    (hφ : cond φ x h' = 2⁻¹) (hφ' : cond φ' x h' = 4⁻¹) {ε ε' : ℝ≥0∞} (hε : ε ≤ 8⁻¹)
    (hε' : ε' ≤ 8⁻¹) : ¬ (Validates ν φ x ε ∧ Validates ν φ' x ε')
```

```lean
/-- **An instance of two generic facts** (`Kernel.IsComputable.exists_universal_validates` and
`not_validates_half_and_quarter`); the same statement holds for any two computable kernels with
predictions `1/2` and `1/4`. For each `m` there is a universal machine, depending on `m`, for
which the census version is validated and the address version is not: after `m` survival
filters, at the incubator, it validates the census (halfer) version at a level at most `1/8`
and does not validate the address version at any level up to `1/8`. -/
theorem exists_universal_validates_census_not_address (m : ℕ) :
    ∃ U : MonoMachine Bool, Universal U ∧
      (∃ ε₀ ≤ 8⁻¹, Validates (M U)
        (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb
        (List.replicate m true) ε₀) ∧
      ∀ ε' ≤ 8⁻¹, ¬ Validates (M U)
        (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb
        (List.replicate m true) ε'
```

```lean
/-- **The same generic instance with the roles exchanged.** For each `m` there is a universal
machine, depending on `m`, for which the address version is validated and the census version is
not: after `m` survival filters, at the incubator, it validates the
address version at a level at most `1/8` and does not validate the census (halfer) version at
any level up to `1/8`. -/
theorem exists_universal_validates_address_not_census (m : ℕ) :
    ∃ U : MonoMachine Bool, Universal U ∧
      (∃ ε₀ ≤ 8⁻¹, Validates (M U)
        (Experiment.filterThenEvent survival incubator.addressBridge m).pathProb
        (List.replicate m true) ε₀) ∧
      ∀ ε' ≤ 8⁻¹, ¬ Validates (M U)
        (Experiment.filterThenEvent survival incubator.censusBridge m).pathProb
        (List.replicate m true) ε'
```

```lean
theorem KP_pure_ne {a b : Bool × ℕ} (h : b ≠ a) : (PrefixMachine.pure a).KP b = ⊤
```

```lean
/-- **The odds of `Experiment.exists_filterThenEvent_frozen_odds` are not odds "in `M U`".** For
every universal `U`, a prefix machine `V` exists for which the decomposition of `M U` that `V`
produces gives the address version against the census version the odds `⊤`, at the event time
`0` and the empty history. The example is degenerate: `V = pure (false, 0)` gives the census
component the weight `0`. -/
theorem exists_prefixMachine_odds_eq_top {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, 0)) *
          (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, 0)) *
          (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb h + ρ h) ∧
      share (M U) (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = ⊤
```

```lean
/-- For the same `U`, the same two hypotheses and the same history, another prefix machine gives
a decomposition of `M U` with the odds `0`. Degenerate in the same way: `V = pure (true, 0)`
gives the address component the weight `0`. -/
theorem exists_prefixMachine_odds_eq_zero {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, 0)) *
          (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, 0)) *
          (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb h + ρ h) ∧
      share (M U) (Experiment.filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (Experiment.filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = 0
```

```lean
theorem is needed.** Once the incubator's coin
has been seen to be heads, the odds of the address version against the census version are half
the prior odds: `a₀ * (1/4) / (a₁ * (1/2))`. -/
```


## `SOA/Stream/UniversalMixture.lean`

```lean
theorem to the mixture and then simulates the
resulting machine in `U`. Levin's theorem is proved here for the binary alphabet only, so all
results about `M U` in this file are for `MonoMachine Bool`.
```

```lean
theorem as used in `SOA.Solomonoff.Levin`;
Li–Vitányi, *An Introduction to Kolmogorov Complexity*, §4.5 for mixtures of enumerable
semimeasures (cited from memory, not checked against the text).
-/
```

```lean
/-- The posterior share after the history `h` of a component `c * φ` of `ν`. When
`ν = c * φ + ρ`, this is the posterior weight of `φ` in the two-part mixture. -/
noncomputable def share (ν φ : List α → ℝ≥0∞) (c : ℝ≥0∞) (h : List α) : ℝ≥0∞ := c * φ h / ν h
```

```lean
/-- The **component weight** of `φ` in `ν`: the supremum of the weights `a` for which
`ν = a * φ + ρ` with `ρ` a semimeasure. It does not depend on a choice of decomposition; the
weight of any particular decomposition is a lower bound for it (`le_componentWeight`). Nothing
else about it is proved in this file. -/
noncomputable def componentWeight (ν φ : List α → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {a | ∃ ρ : List α → ℝ≥0∞, IsSemimeasure ρ ∧ ∀ h, ν h = a * φ h + ρ h}
```

```lean
/-- The weight of a decomposition is at most the component weight (by definition). -/
theorem le_componentWeight (hρ : IsSemimeasure ρ) (hν : ∀ x, ν x = c * φ x + ρ x) :
    c ≤ componentWeight ν φ
```

```lean
theorem share_le_one (hle : c * φ h ≤ ν h) : share ν φ c h ≤ 1
```

```lean
/-- **Frozen odds of two chosen weights.** Two components of `ν` that give the history `h` the
same probability have shares in the ratio of their weights. This is arithmetic: it holds for any
`c`, `c'` with `c * φ h ≤ ν h` and `c' * φ' h ≤ ν h`, and says nothing about which weights a
hypothesis has in `ν`. -/
theorem share_div_share_of_eq (hle : c * φ h ≤ ν h) (hle' : c' * φ' h ≤ ν h)
    (heq : φ h = φ' h) (h0 : φ' h ≠ 0) (htop : φ' h ≠ ⊤) (hν : ν h ≠ ⊤) :
    share ν φ c h / share ν φ' c' h = c / c'
```

```lean
/-- A component of `ν` whose likelihood on `h` equals that of another component has posterior
share at most its prior share `c / (c + c')` against that one. -/
theorem share_le_of_eq (hle : c * φ h + c' * φ' h ≤ ν h) (heq : φ h = φ' h) (h0 : φ' h ≠ 0)
    (htop : φ' h ≠ ⊤) : share ν φ c h ≤ c / (c + c')
```

```lean
/-- A component `c * φ` of `ν` is validated by `h` at the level one minus its share. -/
theorem validates_share (hφ : IsSemimeasure φ) (hρ : IsSemimeasure ρ)
    (hν : ∀ x, ν x = c * φ x + ρ x) (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    Validates ν φ h (1 - share ν φ c h)
```

```lean
/-- **Predictions of a semimeasure with two named components.** If `ν = c₀ φ₀ + c₁ φ₁ + ρ`, its
prediction after `h` is the share-weighted sum of the predictions of `φ₀` and `φ₁`, plus the
part of the remainder. -/
theorem cond_eq_share_add_share_add {φ₀ φ₁ : List α → ℝ≥0∞} {c₀ c₁ : ℝ≥0∞}
    (h₀ : IsSemimeasure φ₀) (h₁ : IsSemimeasure φ₁)
    (hν : ∀ x, ν x = c₀ * φ₀ x + c₁ * φ₁ x + ρ x) (h h' : List α) :
    cond ν h h' = share ν φ₀ c₀ h * cond φ₀ h h' + share ν φ₁ c₁ h * cond φ₁ h h' +
      ρ (h ++ h') / ν h
```

```lean
/-- Two validations at different levels bound the difference of the validated predictions. -/
theorem Validates.one_sub_mul_le_add {ε ε' : ℝ≥0∞} (hv : Validates ν φ h ε)
    (hv' : Validates ν φ' h ε') (h' : List α) :
    (1 - ε) * cond φ h h' ≤ (1 - ε') * cond φ' h h' + ε'
```

```lean
/-- The sum of two semimeasures is a semimeasure when its value at the empty history is at most
`1`. -/
theorem IsSemimeasure.add_of_nil_le {μ : List α → ℝ≥0∞} (hμ : IsSemimeasure μ)
    (hρ : IsSemimeasure ρ) (h1 : μ [] + ρ [] ≤ 1) : IsSemimeasure fun h => μ h + ρ h where
  nil_le := h1
  superadditive h s
```

```lean
/-- A semimeasure on bits in the form used by Levin's theorem. -/
theorem IsSemimeasure.add_le_bool {ν : List Bool → ℝ≥0∞} (hν : IsSemimeasure ν)
    (x : List Bool) : ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x
```

```lean
/-- **Two members of a mixture with a remainder.** If `ν = mixture a φ + ρ`, then for distinct
indices `i`, `j` the rest is again a semimeasure: `ν = a i * φ i + a j * φ j + ρ'`. -/
theorem exists_eq_add_add_of_mixture {ι : Type*} {a : ι → ℝ≥0∞} {φ : ι → List α → ℝ≥0∞}
    (ha : ∑' i, a i ≤ 1) (hφ : ∀ i, IsSemimeasure (φ i)) (hρ : IsSemimeasure ρ)
    (hν1 : ν [] ≤ 1) (hν : ∀ h, ν h = mixture a φ h + ρ h) {i j : ι} (hij : i ≠ j) :
    ∃ ρ' : List α → ℝ≥0∞, IsSemimeasure ρ' ∧
      ∀ h, ν h = a i * φ i h + a j * φ j h + ρ' h
```

```lean
/-- **A hypothesis family inside a universal `M`, weighted by `2^{-V.KP}`.** Let `U` be a universal
monotone machine on bits, `V` a prefix machine on the index type `ι`, and `φ i` semimeasures on
bit strings, lower semicomputable jointly in `i` and the history. Then there are a constant `k`
and a semimeasure `ρ` with

  `M U h = ∑' i, 2^{-k} * 2^{-V.KP i} * φ i h + ρ h`  for every history `h`.

The constant `k` does not depend on `i` or `h`. `V` is arbitrary; for an optimal `V`, `V.KP` is
prefix complexity (`PrefixMachine.exists_optimal`). This is one decomposition of `M U`. Its
weights are lower bounds for `componentWeight (M U) (φ i)`; that is proved in Lean only for the
event family (`Experiment.exists_weight_le_componentWeight` in `SOA.Stream.UniversalBridge`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_mixture_twoPowNeg_KP_add
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ h + ρ h
```

```lean
/-- **Frozen odds of the components of one decomposition.** In the decomposition of
`Universal.exists_M_eq_mixture_twoPowNeg_KP_add`, two members `i`, `j` of the family that give a
history `h` the same nonzero probability have shares in the ratio `2^{-V.KP i} / 2^{-V.KP j}`.
The ratio does not depend on `h`, and the constant `2^{-k}` of the embedding cancels.

These are the odds of the two components of this decomposition, not of the hypotheses in `M U`:
`V` is any prefix machine, and other choices of `V` decompose the same `M U` with other odds,
`⊤` and `0` included (`exists_prefixMachine_odds_eq_top`, `exists_prefixMachine_odds_eq_zero` in
`SOA.Stream.UniversalBridge`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_share_div_share_eq
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h = mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ h + ρ h) ∧
      ∀ (i j : ι) (h : List Bool), φ i h = φ j h → φ j h ≠ 0 →
        share (M U) (φ i) (2⁻¹ ^ k * twoPowNeg (V.KP i)) h /
            share (M U) (φ j) (2⁻¹ ^ k * twoPowNeg (V.KP j)) h =
          twoPowNeg (V.KP i) / twoPowNeg (V.KP j)
```

```lean
/-- The switch machine simulates its second machine after every `k`-bit word other than
`k` zeros. -/
theorem switch_simulates_of_ne (k : ℕ) (U D : MonoMachine β) {c : List Bool} (hc : c.length = k)
    (hne : c ≠ List.replicate k false) : Simulates (switch k U D) D c
```

```lean
/-- **The switch machine as a mixture.** `M (switch k U D) = C * M D + ρ` with a semimeasure `ρ`
of total mass `1 - C ≤ 2^{-k}`: all but one of the `k`-bit words lead to `D`. -/
theorem exists_M_switch_eq (k : ℕ) (U D : MonoMachine β) :
    ∃ (C : ℝ≥0∞) (ρ : List β → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M (switch k U D) h = C * M D h + ρ h) ∧ C + ρ [] = 1 ∧ ρ [] ≤ 2⁻¹ ^ k
```

```lean
/-- **The switch result of `SOA.Solomonoff.LDependence`, in `Validates` form.** For every
monotone machine `D`, every history `x` that `D` can produce and every `ε ≠ 0`, some universal
machine validates `M D` after `x` at a level at most `ε`. The machine is `switch k U₀ D` for a
universal `U₀` and large `k`: all but `2^{-k}` of its prior mass runs `D`. The machine depends
on `D`, `x` and `ε`. -/
theorem exists_universal_validates {U₀ : MonoMachine β} (hU₀ : Universal U₀) (D : MonoMachine β)
    {x : List β} (hx : M D x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine β, Universal U ∧ ∃ ε' ≤ ε, Validates (M U) (M D) x ε'
```


## `SOA/Stream/UniversalSemicomputable.lean`

```lean
/-- Fractions of natural numbers multiply as expected in `ℝ≥0∞`, also with zero denominators. -/
theorem natCast_div_mul_div (a b c d : ℕ) :
    (a : ℝ≥0∞) / b * ((c : ℝ≥0∞) / d) = ((a * c : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞)
```

```lean
/-- Fractions of natural numbers with nonzero denominators add as expected in `ℝ≥0∞`. -/
theorem natCast_div_add_div (a c : ℕ) {b d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℝ≥0∞) / b + (c : ℝ≥0∞) / d =
      ((a * d + c * b : ℕ) : ℝ≥0∞) / ((b * d : ℕ) : ℝ≥0∞)
```

```lean
/-- The product of the suprema of two increasing sequences is the supremum of the products. -/
theorem iSup_mul_iSup_of_monotone {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) * ⨆ n, g n = ⨆ n, f n * g n
```

```lean
/-- A supremum over stages of the stage's partial sum is the sum of the suprema, for terms that
increase with the stage. -/
theorem iSup_sum_range_eq_tsum {F : ℕ → ℕ → ℝ≥0∞} (hF : ∀ k, Monotone (F k)) :
    ⨆ n, ∑ k ∈ Finset.range n, F k n = ∑' k, ⨆ n, F k n
```

```lean
/-- **Products of lower semicomputable functions are lower semicomputable.** -/
theorem LowerSemicomputable.mul {β : Type} [Primcodable β] {f g : β → ℝ≥0∞}
    (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b * g b
```

```lean
/-- The sum `num / den` of two fractions. -/
def addFrac (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
```

```lean
/-- The sum of the first `n` fractions of a sequence, as a fraction. -/
def fracSum (t : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => addFrac (fracSum t k) (t k)
```

```lean
theorem fracSum_snd_ne_zero {t : ℕ → ℕ × ℕ} (ht : ∀ k, (t k).2 ≠ 0) (n : ℕ) :
    (fracSum t n).2 ≠ 0
```

```lean
theorem fracSum_eq {t : ℕ → ℕ × ℕ} (ht : ∀ k, (t k).2 ≠ 0) (n : ℕ) :
    ((fracSum t n).1 : ℝ≥0∞) / (fracSum t n).2 =
      ∑ k ∈ Finset.range n, ((t k).1 : ℝ≥0∞) / (t k).2
```

```lean
/-- The `k`-th term at stage `n` of the sum over an encodable index type. -/
def sumTerm {ι β : Type} [Encodable ι] (q : ι × β → ℕ → ℕ × ℕ) (b : β) (n k : ℕ) : ℕ × ℕ :=
  ((decode₂ ι k).map fun i => q (i, b) n).getD (0, 1)
```

```lean
/-- **Countable sums of lower semicomputable functions are lower semicomputable.** If
`(i, b) ↦ f (i, b)` is lower semicomputable, so is `b ↦ ∑' i, f (i, b)`. -/
theorem LowerSemicomputable.tsum {ι β : Type} [Primcodable ι] [Primcodable β]
    {f : ι × β → ℝ≥0∞} (hf : LowerSemicomputable f) :
    LowerSemicomputable fun b => ∑' i, f (i, b)
```

```lean
/-- The running product of the next-symbol fractions along the first `k` symbols of `h`. -/
def pathFrac {α : Type*} [Inhabited α] (q : List α × α → ℕ × ℕ) (h : List α) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((pathFrac q h k).1 * (q (h.take k, h.getI k)).1,
      (pathFrac q h k).2 * (q (h.take k, h.getI k)).2)
```

```lean
theorem pathFrac_eq {α : Type*} [Fintype α] [Inhabited α] {κ : Kernel α} {q : List α × α → ℕ × ℕ}
    (hq : ∀ h a, κ h a = ((q (h, a)).1 : ℝ≥0∞) / (q (h, a)).2) (h : List α) :
    ∀ k ≤ h.length,
      ((pathFrac q h k).1 : ℝ≥0∞) / (pathFrac q h k).2 = κ.pathProb (h.take k)
  | 0, _ => by simp [pathFrac]
  | k + 1, hk => by
    have hk' : k < h.length := hk
    rw [pathFrac, ← natCast_div_mul_div, pathFrac_eq hq h k hk'.le, List.take_add_one,
      List.getElem?_eq_getElem hk', Option.toList_some, Kernel.pathProb_append_singleton, hq,
      List.getI_eq_getElem _ hk']
```

```lean
/-- A **uniformly computable family of rational kernels**: the next-symbol probabilities of
`κ i` are fractions `num / den` of natural numbers, computed by one computable function of the
index, the history and the next symbol. -/
def Kernel.IsComputableFamily (κ : ι → Kernel α) : Prop :=
  ∃ q : ι × List α × α → ℕ × ℕ, Computable q ∧
    ∀ i h a, κ i h a = ((q (i, h, a)).1 : ℝ≥0∞) / (q (i, h, a)).2
```

```lean
/-- A **computable rational kernel**: its next-symbol probabilities are fractions of natural
numbers computed by a computable function of the history and the next symbol. -/
def Kernel.IsComputable (κ : Kernel α) : Prop := Kernel.IsComputableFamily fun _ : Unit => κ
```

```lean
/-- **The semimeasures of a computable family of kernels are lower semicomputable**, jointly in
the index and the history. (They are in fact computable: the approximating sequence is
constant.) -/
theorem lowerSemicomputable_pathProb [Inhabited α] {κ : ι → Kernel α}
    (hκ : IsComputableFamily κ) :
    LowerSemicomputable fun p : ι × List α => (κ p.1).pathProb p.2
```

```lean
/-- Reindexing a computable family along a computable map. -/
theorem comp {ι' : Type} [Primcodable ι'] {κ : ι → Kernel α} (hκ : IsComputableFamily κ)
    {g : ι' → ι} (hg : Computable g) : IsComputableFamily fun j => κ (g j)
```

```lean
/-- Each member of a computable family is a computable kernel. -/
theorem isComputable {κ : ι → Kernel α} (hκ : IsComputableFamily κ) (i : ι) :
    (κ i).IsComputable
```

```lean
/-- A finite family of rules that do not depend on the history and take rational values is a
computable family. -/
theorem of_finite [Finite ι] {κ : ι → Kernel α}
    (hκ : ∀ i a, ∃ n d : ℕ, ∀ h, κ i h a = (n : ℝ≥0∞) / d) : IsComputableFamily κ
```

```lean
/-- **Exceptions at a time are uniformly computable.** If `κ` and `κ'` are computable families,
so is the family "`κ i`, except `κ' i` at time `m`", indexed by `(i, m)`. -/
theorem exceptAt {κ κ' : ι → Kernel α} (hκ : IsComputableFamily κ)
    (hκ' : IsComputableFamily κ') :
    IsComputableFamily fun p : ι × ℕ => (κ p.1).exceptAt (κ' p.1) p.2
```

```lean
/-- The semimeasure of a computable rational kernel is lower semicomputable. -/
theorem Kernel.IsComputable.lowerSemicomputable_pathProb [Inhabited α] {κ : Kernel α}
    (hκ : κ.IsComputable) : LowerSemicomputable κ.pathProb
```


## `SOA/Stream/Validation.lean`

```lean
/-- **Validation** (Armstrong §1.4). The history `h` validates the model `φ` for the prior `ν` at
level `ε`: after `h`, the prior's predictions are those of `φ` with weight `1 - ε` plus an error
semimeasure with weight `ε`. -/
def Validates (ν φ : List α → ℝ≥0∞) (h : List α) (ε : ℝ≥0∞) : Prop :=
  ∃ e : List α → ℝ≥0∞, IsSemimeasure e ∧
    ∀ h', cond ν h h' = (1 - ε) * cond φ h h' + ε * e h'
```

```lean
/-- After a validating history the prior dominates the model with constant `1 - ε`. -/
theorem Validates.le_cond (hv : Validates ν φ h ε) (h' : List α) :
    (1 - ε) * cond φ h h' ≤ cond ν h h'
```

```lean
/-- After a validating history the prior exceeds the model's share by at most `ε`. -/
theorem Validates.cond_le (hv : Validates ν φ h ε) (h' : List α) :
    cond ν h h' ≤ (1 - ε) * cond φ h h' + ε
```

```lean
/-- Models with the same predictions after `h` are validated together (§1.4: "if `φ` and `φ'`
have the same probability distributions, then if `h` validates one, it will automatically
validate the other"). -/
theorem validates_congr (hφ : ∀ h', cond φ h h' = cond φ' h h') :
    Validates ν φ h ε ↔ Validates ν φ' h ε
```

```lean
/-- Two models that differ by a constant factor on the extensions of `h` make the same
predictions after `h`, whatever they say about histories that are not extensions of `h`. -/
theorem cond_eq_of_forall_append_eq_mul {k : ℝ≥0∞} (hk0 : k ≠ 0) (hktop : k ≠ ⊤)
    (hφ : ∀ h', φ' (h ++ h') = k * φ (h ++ h')) (h' : List α) : cond φ' h h' = cond φ h h'
```

```lean
/-- **Validation does not see counterfactual worlds** (§2.2.1). If `φ'` agrees with `φ` up to a
constant factor on the extensions of `h`, then `h` validates both or neither. -/
theorem validates_iff_of_forall_append_eq_mul {k : ℝ≥0∞} (hk0 : k ≠ 0) (hktop : k ≠ ⊤)
    (hφ : ∀ h', φ' (h ++ h') = k * φ (h ++ h')) : Validates ν φ' h ε ↔ Validates ν φ h ε
```

```lean
/-- If `h` validates both `φ` and `φ'` at level `ε`, their predictions after `h` differ by at
most `ε / (1 - ε)`. -/
theorem Validates.one_sub_mul_le (hv : Validates ν φ h ε) (hv' : Validates ν φ' h ε)
    (h' : List α) : (1 - ε) * cond φ h h' ≤ (1 - ε) * cond φ' h h' + ε
```

```lean
/-- **Markedly different models are not validated together.** If one model gives a continuation
probability `1/2` and another gives it `1/3`, no history validates both at a level below `1/7`.
(Armstrong to Kosoy: "since that approach generates a markedly different probability for H (1/2
rather than 1/3), it can't be validated at the same time as the other model".) -/
theorem not_validates_both {h' : List α} (hφ : cond φ h h' = 2⁻¹) (hφ' : cond φ' h h' = 3⁻¹)
    (hε : ε < 7⁻¹) : ¬ (Validates ν φ h ε ∧ Validates ν φ' h ε)
```

```lean
/-- **Validation as domination.** For a measure `φ` and a semimeasure `ν`, the history `h`
validates `φ` at level `ε` exactly when `(1 - ε) * φ(h' | h) ≤ ν(h' | h)` for every
continuation `h'`. -/
theorem validates_iff_forall_le (hν : IsSemimeasure ν) (hφ : IsMeasure φ) (hνh : ν h ≠ 0)
    (hφh : φ h ≠ 0) (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) :
    Validates ν φ h ε ↔ ∀ h', (1 - ε) * cond φ h h' ≤ cond ν h h'
```

```lean
/-- For a measure `φ`, validation at one level gives validation at every larger level. -/
theorem Validates.mono (hν : IsSemimeasure ν) (hφ : IsMeasure φ) (hνh : ν h ≠ 0) (hφh : φ h ≠ 0)
    (hv : Validates ν φ h ε) {ε' : ℝ≥0∞} (hle : ε ≤ ε') (hε' : ε' ≤ 1) : Validates ν φ h ε'
```

```lean
/-- If `ν = c * φ + ρ` with `φ` and `ρ` semimeasures, then `h` validates `φ` at level
`1 - c * φ h / ν h`, one minus the share of `c * φ` in `ν h`. -/
theorem validates_of_eq_add (hφ : IsSemimeasure φ) (hρ : IsSemimeasure ρ)
    (hν : ∀ x, ν x = c * φ x + ρ x) (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    Validates ν φ h (1 - c * φ h / ν h)
```

```lean
/-- **Validation from dominance.** A semimeasure `ν` that dominates a measure `φ` with constant
`c` validates it after `h` at level `1 - c * φ h / ν h`. -/
theorem validates_of_dominates [Fintype α] (hν : IsSemimeasure ν) (hφ : IsMeasure φ)
    (hdom : ∀ x, c * φ x ≤ ν x) (h0 : ν h ≠ 0) : Validates ν φ h (1 - c * φ h / ν h)
```

```lean
/-- **Validation is posterior weight.** In a mixture, the history `h` validates hypothesis `i` at
level `1 - posterior i h`. -/
theorem validates_posterior (ha : ∑' i, a i ≤ 1) (hμ : ∀ i, IsSemimeasure (μ i)) (i : ι)
    (h0 : mixture a μ h ≠ 0) :
    Validates (mixture a μ) (μ i) h (1 - posterior a μ i h)
```

```lean
/-- **No smaller level.** If some continuation of `h` is allowed by hypothesis `i` and by no
other hypothesis of the mixture, then `h` validates `i` at level `ε` only if
`1 - ε ≤ posterior i h`. -/
theorem Validates.le_posterior {ε : ℝ≥0∞} {i : ι} (hv : Validates (mixture a μ) (μ i) h ε)
    (hμ : ∀ i, IsSemimeasure (μ i)) {h' : List α} (hi : a i * μ i (h ++ h') ≠ 0)
    (hother : ∀ j, j ≠ i → a j * μ j (h ++ h') = 0) : 1 - ε ≤ posterior a μ i h
```

```lean
/-- **A universal prior validates the machines it simulates, at the level of their posterior
weight.** If `U` simulates `T` after the code `w`, then every history `h` that `U` can produce
validates `M T` for `M U` at level `1 - 2^{-|w|} * M T h / M U h`. -/
theorem _root_.SOA.Solomonoff.Simulates.validates {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) {h : List β} (h0 : M U h ≠ 0) :
    Validates (M U) (M T) h (1 - 2⁻¹ ^ w.length * M T h / M U h)
```

```lean
/-- A stream semimeasure on bits is a bit semimeasure in the sense of
`SOA.Solomonoff.IsBitSemimeasure`. -/
theorem IsSemimeasure.isBitSemimeasure (hν : IsSemimeasure ν) :
    IsBitSemimeasure fun x => (ν x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le
```

```lean
/-- **Validation in total variation.** After `h`, the predictions of `ν` and `φ` for the next
`k` symbols are within `ε` of each other in `ℓ¹` distance (twice the total variation distance),
for every horizon `k`. -/
def ValidatesInVariation (ν φ : List Bool → ℝ≥0∞) (h : List Bool) (ε : ℝ) : Prop :=
  ∀ k, blockDist (fun x => (ν x).toReal) (fun x => (φ x).toReal) h k ≤ ε
```

```lean
/-- Armstrong's validation at level `ε` implies validation in total variation at level `2 ε`. -/
theorem Validates.validatesInVariation (hφ : IsSemimeasure φ) (hv : Validates ν φ h ε)
    (hε : ε ≤ 1) : ValidatesInVariation ν φ h (2 * ε.toReal)
```

```lean
/-- **Validation in total variation follows from dominance** (merging of opinions,
`SOA.Solomonoff.ae_mergesAlong`). If the semimeasure `ν` dominates the measure `φ`, then along
`φ`-almost every stream, for every `ε > 0` all sufficiently long histories validate `φ` in total
variation at level `ε`. -/
theorem ae_eventually_validatesInVariation (hν : IsSemimeasure ν) (hφ : IsMeasure φ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hdom : ∀ x, c * φ x ≤ ν x) :
    ∀ᵐ z ∂seqMeasure φ, ∀ ε > 0, ∀ᶠ n in atTop, ValidatesInVariation ν φ (z.take n) ε
```

```lean
/-- The probability `1 / (n + 2)²` of the rare event at time `n`. -/
noncomputable def p (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 2) ^ 2
```

```lean
/-- The probability `(n + 1) (n + 3) / (n + 2)²` that the rare event does not happen at time
`n`. -/
noncomputable def q (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1) * (n + 3) / ((n : ℝ≥0) + 2) ^ 2
```

```lean
theorem p_add_q (n : ℕ) : p n + q n = 1
```

```lean
/-- The true model: at each time `n` the event `true` has probability `1 / (n + 2)²`. -/
noncomputable def rare : Kernel Bool where
  toFun x b := if b then (p x.length : ℝ≥0∞) else q x.length
  sum_le_one x := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    exact_mod_cast (p_add_q x.length).le
```

```lean
/-- The rival model: the event never happens. -/
def quiet : Kernel Bool where
  toFun _ b := if b then 0 else 1
  sum_le_one _ := by simp
```

```lean
theorem rare_isStochastic : rare.IsStochastic := fun x => by
  change ∑ b : Bool, (if b = true then (p x.length : ℝ≥0∞) else q x.length) = 1
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact_mod_cast p_add_q x.length
```

```lean
/-- Under the true model, the event has not happened by time `n` with probability
`(n + 2) / (2 (n + 1))`. -/
theorem rare_pathProb_replicate (n : ℕ) :
    rare.pathProb (List.replicate n false) = (((n : ℝ≥0) + 2) / (2 * (n + 1)) : ℝ≥0)
```

```lean
/-- The event never happens with probability at least `1/2`. -/
theorem half_le_rare_pathProb (n : ℕ) : 2⁻¹ ≤ rare.pathProb (List.replicate n false)
```

```lean
theorem quiet_pathProb_replicate (n : ℕ) : quiet.pathProb (List.replicate n false) = 1
```

```lean
/-- The prior: equal weights on the true model and on "it never happens". -/
noncomputable def prior : List Bool → ℝ≥0∞ :=
  mixture (fun _ : Bool => 2⁻¹) fun b => bif b then quiet.pathProb else rare.pathProb
```

```lean
theorem isSemimeasure_prior : IsSemimeasure prior
```

```lean
/-- The prior dominates the true model. -/
theorem half_mul_rare_le_prior (x : List Bool) : 2⁻¹ * rare.pathProb x ≤ prior x
```

```lean
/-- **Dominance and merging do not give validation as stated in §1.4.** While the rare event has
not happened (probability at least `1/2` under the true model, `half_le_rare_pathProb`), the
history does not validate the true model at any level below `1/2`. -/
theorem not_validates_rare (n : ℕ) {ε : ℝ≥0∞} (hε : ε < 2⁻¹) :
    ¬ Validates prior rare.pathProb (List.replicate n false) ε
```

```lean
/-- The true model's probability of the event at time `n`. -/
theorem cond_rare_true (n : ℕ) :
    cond rare.pathProb (List.replicate n false) [true] = (p n : ℝ≥0∞)
```

```lean
/-- Nevertheless the prior and the true model give the event probabilities that differ by at
most `1 / (n + 2)²`: both are at most that. -/
theorem cond_prior_true_le (n : ℕ) :
    cond prior (List.replicate n false) [true] ≤ (p n : ℝ≥0∞)
```


## `SOA/UDASSA.lean`

```lean
/-- An observer-moment is its content: weight `1` on the content `m`, if the moment exists
(`content x = some m`). -/
def momentKernel (content : O × T → Option (List α)) (x : O × T) (m : List α) : ℝ≥0∞ :=
  if content x = some m then 1 else 0
```

```lean
/-- **The UDASSA measure** of "the current moment's content is `m`, and the world lies in `E`":
the moment bridge weight of all moments with content `m`. -/
noncomputable def udassaJoint (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) : ℝ≥0∞ :=
  General.joint μ b (momentKernel content) m E
```

```lean
/-- The ASSA posterior over worlds given the current moment. -/
noncomputable def udassaPost (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) : ℝ≥0∞ :=
  General.post μ b (momentKernel content) m E
```

```lean
theorem udassaPost_eq (μ : Measure W) (b : General.Bridge W (O × T))
    (content : O × T → Option (List α)) (m : List α) (E : Set W) :
    udassaPost μ b content m E = udassaJoint μ b content m E / udassaJoint μ b content m Set.univ
```

```lean
/-- SOA's kernel: the observer's stream begins with `h`. -/
def streamKernel (life : O → List α) (o : O) (h : List α) : ℝ≥0∞ :=
  if h <+: life o then 1 else 0
```

```lean
/-- Moment `(o, t)` exists while `t ≤ |life o|`, and its content is the history so far. -/
def clockContent {N : ℕ} (life : O → List α) (x : O × Fin (N + 1)) : Option (List α) :=
  if x.2.val ≤ (life x.1).length then some ((life x.1).take x.2) else none
```

```lean
/-- The moment bridge that names the observer with `b` and the time with a code of weight
`τ t`. -/
noncomputable def clockBridge {N : ℕ} (b : General.Bridge W O) (τ : Fin (N + 1) → ℝ≥0∞) :
    General.Bridge W (O × Fin (N + 1)) :=
  ⟨fun w x => b.sel w x.1 * τ x.2⟩
```

```lean
theorem sum_clock {N : ℕ} (life : O → List α) (τ : Fin (N + 1) → ℝ≥0∞) (o : O) {h : List α}
    (hN : h.length ≤ N) :
    ∑ t : Fin (N + 1), τ t * momentKernel (clockContent life) (o, t) h =
      τ ⟨h.length, Nat.lt_succ_of_le hN⟩ * streamKernel life o h
```

```lean
/-- **UDASSA with a clock is SOA times `τ |h|`.** If the moment bridge names the observer
with an SOA bridge `b` and the time with a world- and observer-independent code `τ`, and a
moment's content is the history so far of a deterministic world-independent life, the UDASSA
measure of the current moment `h` is `τ |h|` times SOA's measure of the stream beginning `h`.
The factor varies with `h`; only the posterior over worlds at a fixed `h` agrees
(`udassaPost_clock_eq_post`). -/
theorem udassa_clock_eq {N : ℕ} (μ : Measure W) (b : General.Bridge W O)
    (τ : Fin (N + 1) → ℝ≥0∞) (hτ : ∀ t, τ t ≠ ⊤) (life : O → List α) {h : List α}
    (hN : h.length ≤ N) (E : Set W) :
    udassaJoint μ (clockBridge b τ) (clockContent life) h E =
      τ ⟨h.length, Nat.lt_succ_of_le hN⟩ * General.joint μ b (streamKernel life) h E
```

```lean
/-- **The ASSA posterior with a clock is SOA's posterior** (for a fixed current moment `h`;
deterministic world-independent lives, world- and observer-independent time code). -/
theorem udassaPost_clock_eq_post {N : ℕ} (μ : Measure W) (b : General.Bridge W O)
    (τ : Fin (N + 1) → ℝ≥0∞) (hτ : ∀ t, τ t ≠ ⊤) (life : O → List α) {h : List α}
    (hN : h.length ≤ N) (hτ0 : τ ⟨h.length, Nat.lt_succ_of_le hN⟩ ≠ 0) (E : Set W) :
    udassaPost μ (clockBridge b τ) (clockContent life) h E =
      General.post μ b (streamKernel life) h E
```

```lean
/-- On two worlds with counting measure, a posterior is a ratio of the two worlds' weights. -/
theorem post_count_bool {O' H : Type*} [Fintype O'] (b : General.Bridge Bool O')
    (K : O' → H → ℝ≥0∞) (h : H) :
    General.post Measure.count b K h {true} =
      (∑ o, b.sel true o * K o h) /
        ((∑ o, b.sel true o * K o h) + ∑ o, b.sel false o * K o h)
```

```lean
/-- One observer per world: world `w`'s observer is `w`. -/
def own : General.Bridge Bool Bool := ⟨fun w o => if o = w then 1 else 0⟩
```

```lean
/-- A short life `[e]` in world `false`, a long life `[e, f]` in world `true`. -/
def longevityLife (o : Bool) : List Bool := if o then [false, true] else [false]
```

```lean
/-- **SOA: having seen `[e]`, the two worlds stay `1/2 : 1/2`.** Both streams begin with `e`. -/
theorem longevity_soa :
    General.post Measure.count own (streamKernel longevityLife) [false] {true} = 2⁻¹
```

```lean
/-- The census over moments: name the observer, then one of *her* moments uniformly. -/
noncomputable def momentCensus : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w ∧ 1 ≤ x.2.val ∧ x.2.val ≤ (longevityLife x.1).length then
    ((longevityLife x.1).length : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
/-- **UDASSA with a census over moments: `1/3`.** The long life spreads its weight over two
moments, so the current moment `[e]` is half as likely in the long-life world. This is a property
of the census bridge `momentCensus`; with `momentAddress` the value is `1/2`
(`longevity_udassa_address`). -/
theorem longevity_udassa :
    udassaPost Measure.count momentCensus (clockContent longevityLife) [false] {true} =
      3⁻¹
```

```lean
/-- Forgetful Sleeping Beauty: heads (`false`), one awakening; tails (`true`), two, the second
after an amnesia drug. Every awakening is experienced as `awake` (`false`). -/
def forgetLife (o : Bool) : List Bool := if o then [false, false] else [false]
```

```lean
/-- **SOA with one tails stream: `1/2`.** One stream per world, and both begin with `awake`.
`SOA.Forgetful` instead gives tails two streams `(T, Mon)`, `(T, Tue)`. -/
theorem forgetful_soa :
    General.post Measure.count own (streamKernel forgetLife) [false] {true} = 2⁻¹
```

```lean
/-- Memoryless moments: a moment's content is only the present experience. -/
def forgetContent (x : Bool × Fin 3) : Option (List Bool) :=
  if 1 ≤ x.2.val ∧ x.2.val ≤ (forgetLife x.1).length then some [false] else none
```

```lean
/-- The address bridge over moments: weight `1` on every moment of the world's observer. -/
def momentAddress : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w then 1 else 0⟩
```

```lean
/-- **UDASSA with memoryless moments and an address over moments: `2/3`.** Tails has two
moments with content `awake`, each of weight `1`. A census over moments gives `1/2`
(`forgetful_udassa_census`). -/
theorem forgetful_udassa :
    udassaPost Measure.count momentAddress forgetContent [false] {true} = 2 / 3
```

```lean
/-- **UDASSA with memory-carrying moments and a clock: `1/2`, as `forgetful_soa` (the
one-tails-stream model).** -/
theorem forgetful_udassa_memory :
    udassaPost Measure.count (clockBridge (N := 2) own fun _ => 1) (clockContent forgetLife)
      [false] {true} = 2⁻¹
```

```lean
/-- `momentCensus`'s recipe (name the observer, then one of her moments uniformly) on forgetful
Beauty. -/
noncomputable def forgetCensus : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w ∧ 1 ≤ x.2.val ∧ x.2.val ≤ (forgetLife x.1).length then
    ((forgetLife x.1).length : ℝ≥0∞)⁻¹ else 0⟩
```

```lean
/-- **Memoryless moments with a census over moments: `1/2`**, not `2/3`. -/
theorem forgetful_udassa_census :
    udassaPost Measure.count forgetCensus forgetContent [false] {true} = 2⁻¹
```

```lean
/-- A prefix code for the time: moment `1` costs one bit, moment `2` two bits. -/
noncomputable def forgetClock : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w then (if x.2.val = 1 then 2⁻¹ else if x.2.val = 2 then 4⁻¹ else 0)
    else 0⟩
```

```lean
/-- **Memoryless moments with a prefix-coded time: `3/5`.** -/
theorem forgetful_udassa_prefixClock :
    udassaPost Measure.count forgetClock forgetContent [false] {true} = 3 / 5
```

```lean
/-- **Longevity with an address over moments: `1/2`**, no longevity penalty. -/
theorem longevity_udassa_address :
    udassaPost Measure.count momentAddress (clockContent longevityLife) [false] {true} = 2⁻¹
```

```lean
/-- "The content of the moment begins with `m`": the kernel a machine printing the moment's
content contributes to `M`. -/
def prefixKernel (content : O × T → Option (List α)) (x : O × T) (m : List α) : ℝ≥0∞ :=
  match content x with
  | some c => if m <+: c then 1 else 0
  | none => 0
```

```lean
/-- When no moment's content strictly extends `m`, "begins with `m`" is "is `m`". -/
theorem prefixKernel_eq_momentKernel (content : O × T → Option (List α)) {m : List α}
    (hpf : ∀ x c, content x = some c → m <+: c → c = m) (x : O × T) :
    prefixKernel content x m = momentKernel content x m
```

```lean
/-- **Clock contents are not prefix-free**, so `prefixKernel_eq_momentKernel` does not apply to
them: a later moment's content strictly extends an earlier one's. -/
theorem clockContent_not_prefix_free :
    clockContent (N := 2) longevityLife (true, 2) = some [false, true] ∧
      [false] <+: [false, true] ∧ [false, true] ≠ [false]
```

```lean
/-- **The prefix kernel on the longevity example gives `1/2`**, not `longevity_udassa`'s `1/3`:
the machine-side measure differs from `udassaJoint` for clock contents. -/
theorem longevity_prefixKernel :
    General.post Measure.count momentCensus (prefixKernel (clockContent longevityLife))
      [false] {true} = 2⁻¹
```

```lean
/-- The life machine of moment `x`: it prints the moment's content (nothing if there is no such
moment). -/
def contentLife (content : O × T → Option (List α)) : ParamMachine (O × T) α where
  run x _ := (content x).getD []
  mono _ _ _ _ := List.prefix_refl _
  comp := ((Primrec.dom_finite fun x : O × T => (content x).getD []).comp Primrec.fst).to_comp
```

```lean
theorem lifeKernel_contentLife (content : O × T → Option (List α)) (x : O × T) {h : List α}
    (hh : h ≠ []) : lifeKernel (contentLife content) x h = prefixKernel content x h
```

```lean
/-- **Finney-style two-part programs as composite machines.** A world sampler, a bridge that
names an observer-moment, and a machine that prints the moment's content: `M` of the composite is
the joint with the "content begins with `h`" kernel (`prefixKernel`). This is not `udassaJoint`
(exact content) in general: they differ for `clockContent` (`longevity_prefixKernel`), and
Finney's UD measures exact output, whereas `M` measures output beginning with `h`. -/
theorem M_composite_eq_udassaPrefix [MeasurableSpace W] [MeasurableSingletonClass W]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option (O × T)))
    (content : O × T → Option (List α)) {h : List α} (hh : h ≠ []) :
    M (composite Wd Bd (contentLife content)) h =
      General.joint (worldMeasure Wd) (bridgeOf Bd) (prefixKernel content) h Set.univ
```

```lean
/-- **Every universal machine dominates the prefix-kernel measure of every two-part program
class**, with a constant independent of the moment. (This is the prefix-kernel joint, not
`udassaJoint`; see `M_composite_eq_udassaPrefix`.) -/
theorem Universal.dominates_udassaPrefix [MeasurableSpace W] [MeasurableSingletonClass W]
    {U : MonoMachine α} (hU : Universal U) (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option (O × T))) (content : O × T → Option (List α)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, h ≠ [] →
      C * General.joint (worldMeasure Wd) (bridgeOf Bd) (prefixKernel content) h Set.univ ≤
        M U h
```
