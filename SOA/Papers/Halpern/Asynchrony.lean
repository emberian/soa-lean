import SOA.Papers.DeSe.Rules
import SOA.Problems.ElgaLewis
import SOA.Problems.Betting

/-!
# Halpern (2005): conditioning and Reflection in asynchronous systems

J. Y. Halpern, *Sleeping Beauty reconsidered: conditioning and reflection in asynchronous
systems*, Oxford Studies in Epistemology 1 (2005) 111–142,
doi:10.1093/oso/9780199285891.003.0005; read in the arXiv version cs/0410050
(`source/dese/halpern2005.pdf`). The common objects are in `SOA/Papers/DeSe/Rules.lean`.

## Halpern's systems and the temporal model

A *system* is a set of runs; a *point* is a pair `(r, m)`; the agent's *local state* at a point
determines her information set `K_i(r, m)`. In the temporal model of `SOA/Problems/Temporal.lean`
a run is a world, a point is a stage, and the local state of a stage is what it remembers
(`Experiment.recall`). So the information set of a remembered history `h` is

* `centres X h : Evidence W S`: in each world the stages that remember exactly `h`.

A system is *synchronous* when the local state fixes the time; here that is
`(centres X h).Sync`, at most one such stage per world. The two ways of ascribing probability
that Halpern compares are `DeSe.ht` and `DeSe.elga` on these information sets:

* `htCred X E h`, the **HT approach**: "the probability that agent `i` assigns at the point
  `(r, m)` to the points in `r'` is just the probability of the run `r'` conditional on the
  probability of the runs going through the information set".
* `elgaCred X E h`, the **Elga approach**: "giving each and every point in `I` that is on run `r`
  the same probability as that of `r`, and then normalizing". It is `Temporal.sia`
  (`elgaCred_eq_sia`).

## Main results

* `elgaCred_eq_htCred_iff`: **Lemma 3.1** for histories: the two approaches agree at `h` iff all
  worlds through `h` have the same number of stages remembering `h`; in particular whenever the
  information set is synchronous (`elgaCred_eq_htCred_of_sync`), whatever was erased.
  "The real problem is not imperfect recall, but asynchrony."
* `htCred_append_singleton`: **Theorem 4.2**: for stages closed under memory (`MemClosed`), the
  HT credence after one more observation is the HT credence before, conditioned on the worlds
  still open.
* `htCred_reflection`: **Theorem 4.3 / Corollary 4.4** for histories whose continuations
  partition the worlds.
* Sleeping Beauty (`ElgaLewis.lewisExp θ`, Halpern's `R₁` with a coin of bias `β = θ`):
  `htCred_lewis` is `θ, θ, θ` and `elgaCred_lewis` is `θ, θ / (2 - θ), θ`; `elga_sureThing_fails`:
  under the Elga approach the credence in heads changes between Sunday and waking although
  waking is the only thing that can happen: Reflection and the Sure-Thing Principle fail.
* `R₂`: Halpern's system in which Beauty may learn that it is Monday (`r2_learn`, `r2_given`,
  `r2_untold`).
* `halpern_book`: Halpern's mirror image of Hitchcock's book, with the waking bet settled once
  per trial.

## Fidelity

* **Lemma 3.1.** Source: "`Pr^Elga = Pr^HT` iff `|K_i(r,m)({r₁})| = |K_i(r,m)({r₂})|` for all
  runs `r₁, r₂ ∈ R(K_i(r,m))` such that `Pr_i(r_j) ≠ 0`". Proved: `DeSe.elga_eq_ht_iff` for the
  point measures (HT with the uniform split, as in the source) and
  `DeSe.elga_world_eq_ht_world_iff` for the run marginals. Assumed: the prior is positive on
  every world; a world of prior zero is to be left out of `W`, which is the source's proviso.
  Negative test: `elgaCred_lewis` against `htCred_lewis` at waking. Non-vacuity: Sunday and
  "told" are synchronous.
* **Theorem 4.2.** Source: "Let `U` be a run-based event and let `R` be a system where the agents
  have perfect recall. Then `Pr^HT_{r,m+1,i}(U) = Pr^HT_{r,m,i}(U | K_i(r, m+1)^{(r,m)})`."
  Proved for run-based events `E` and one more remembered observation. The hypothesis
  `MemClosed` is the form perfect recall takes here: the stage whose memories a stage continues
  exists in the same world, so a world open after `h ++ [a]` was open after `h`. The history `h` is
  nonempty (no stage remembers the empty history). Negative test:
  `not_memClosed_counterexample` removes the hypothesis and the conclusion fails.
* **Theorem 4.3.** Source, for a system with perfect recall: there exist `α₁, …, α_k` with
  `Pr_i(· | R(K_i(r, 0))) = Σ_j α_j Pr_i(· | R(K_i(r_j, m)))`. Under perfect recall the run sets
  are nested or disjoint, and the proof picks a disjoint subfamily that covers (the other
  weights are zero). Proved here: the partition case only, with `α_j` the present credence of
  the worlds of the `j`-th continuation (non-vacuity: `htCred_reflection_lewis`). The nested
  case and the derivation of nested-or-disjoint from perfect recall are not formalised. Some
  such hypothesis is needed: with overlapping, non-nested continuations the mixture property
  fails for the HT approach (`SOA/Papers/Titelbaum/Technicolor.lean`, `ht_sureThing_fails`).
  That is no error of the source: the coloured papers break perfect recall. The source's sentence "the
  obvious analogue to Corollary 4.4 does not hold for the Elga approach" is
  `elga_sureThing_fails`; `DeSe.elga_reflection` says when it does hold.
* **`R₂`.** Source: "in `R₂`, even if the HT approach is used, if you discover it is Monday in
  run `r₁*` or `r₂*`, then you do indeed ascribe probability 1/2 to heads. On the other hand, in
  `r₁` and `r₂`, where you do not discover it is Monday, you also ascribe probability 1/2 to
  heads when you are woken up, but conditional on it being Monday, you consider the probability
  of heads to be 2/3." The source fixes the probability on runs (§3): "Suppose that probability
  is `α`. In that case, `r₁` and `r₂` both get probability `(1 − α)/2`, while `r₁*` and `r₂*` both
  get probability `α/2`"; `r2Prior θ τ` is that with `τ = α` and a coin of chance `θ`. And §2:
  "on Tuesday in `r₂*`, the agent forgets whether she was woken up on Monday. She is in the same
  local state on Tuesday in `r₂*` as she is on both Monday and Tuesday in `r₂`". So the untold
  waking information set is `{(r₁,1), (r₂,1), (r₂,2), (r₂*,2)}` (`r2Awake`). `r2_learn` (`θ`) and
  `r2_given` (`2θ / (1 + θ)`, with the uniform split, which the HT approach itself does not
  fix) are as stated. The middle claim is **not**: the runs through the untold state are
  `r₁, r₂, r₂*`, and the HT credence in heads there is `θ (1 - τ) / (1 - θ τ)`, which is
  `(1 - α) / (2 - α) < 1/2` for a fair coin (`r2_untold`, `r2_untold_lt`). `1/2` is the limit
  `α → 0`. A slip in the source (arXiv version); its conclusion, that the probability given
  Monday and the probability on learning Monday differ, is unaffected.
* **The books.** Hitchcock's bets and Halpern's are fair, not favourable, so they are stated
  with `FairBook` (zero expectation at the agent's credence, sure loss) and not with
  `Betting.Book`, which asks for strict acceptance. Which of the two books applies is the choice
  of `Betting.Wallet`; the general criterion is `Betting.exists_book_iff`.

## References

* J. Y. Halpern, as above.
* J. Y. Halpern and M. R. Tuttle, *Knowledge, probability, and adversaries*, J. ACM 40 (1993)
  917–962 (the HT approach; cited through Halpern 2005, not read).
* C. Hitchcock, *Beauty and the bets*, Synthese 139 (2004) 405–420 (`source/canon`).
-/

open Finset

namespace SOA.Papers.Halpern

open SOA.Problems SOA.Papers.DeSe

section General

variable {W S α : Type*} [DecidableEq S] [DecidableEq α] (X : Experiment W S α)

/-- The information set of a remembered history: in each world, the stages that remember
exactly `h`. -/
def centres (h : List α) : Evidence W S :=
  fun w => (X.stages w).filter fun s => X.recall w s = h

theorem card_centres (h : List α) (w : W) : (centres X h w).card = stageCount X w h := rfl

/-- Stages are closed under memory: the stage whose memories a stage continues is a stage of
the same world. -/
def MemClosed : Prop :=
  ∀ w s p, s ∈ X.stages w → (X.memory w).parent s = some p → p ∈ X.stages w

variable [Fintype W]

/-- The HT credence in the run-based event `E` at the history `h`. -/
def htCred (E : Finset W) (h : List α) : ℚ := ∑ w ∈ E, (ht X.prior).world (centres X h) w

/-- The Elga credence in the run-based event `E` at the history `h`. -/
def elgaCred (E : Finset W) (h : List α) : ℚ := ∑ w ∈ E, (elga X.prior).world (centres X h) w

/-- **The Elga approach is SIA over stages.** -/
theorem elgaCred_eq_sia (E : Finset W) (h : List α) : elgaCred X E h = sia X E h := by
  simp only [elgaCred, elga_world, card_centres]
  rw [← Finset.sum_div]
  rfl

/-- **Lemma 3.1 for histories.** For a positive prior the two approaches give the same credence
to every run-based event iff the worlds through `h` all have the same number of stages
remembering `h`. -/
theorem elgaCred_eq_htCred_iff (hπ : ∀ w, 0 < X.prior w) (h : List α) :
    (∀ E, elgaCred X E h = htCred X E h) ↔ (centres X h).Uniform := by
  rw [← elga_world_eq_ht_world_iff hπ]
  constructor
  · intro hE w
    simpa [elgaCred, htCred] using hE {w}
  · intro hw E
    exact Finset.sum_congr rfl fun w _ => hw w

/-- **In the synchronous case there is one answer**, whatever has been forgotten. -/
theorem elgaCred_eq_htCred_of_sync (hπ : ∀ w, 0 < X.prior w) {h : List α}
    (hs : (centres X h).Sync) (E : Finset W) : elgaCred X E h = htCred X E h :=
  (elgaCred_eq_htCred_iff X hπ h).2 hs.uniform E

omit [DecidableEq S] [DecidableEq α] [Fintype W] in
/-- Under `MemClosed` a stage that remembers `h ++ [a]` continues a stage that remembers `h`. -/
theorem exists_recall_of_recall_append {h : List α} {a : α} (hc : MemClosed X) (hh : h ≠ [])
    {w : W} {s : S} (hs : s ∈ X.stages w) (hr : X.recall w s = h ++ [a]) :
    ∃ p ∈ X.stages w, X.recall w p = h := by
  cases hp : (X.memory w).parent s with
  | none =>
    rw [Experiment.recall, stream_of_parent_eq_none X _ hp] at hr
    have := congrArg List.length hr
    simp only [List.length_singleton, List.length_append] at this
    exact absurd (List.length_eq_zero_iff.1 (by omega)) hh
  | some p =>
    rw [Experiment.recall, stream_of_parent_eq_some X _ hp] at hr
    exact ⟨p, hc w s p hs hp, (List.append_inj' hr rfl).1⟩

omit [DecidableEq S] in
/-- Under `MemClosed` one more observation opens no new world. -/
theorem worlds_centres_append_subset {h : List α} {a : α} (hc : MemClosed X) (hh : h ≠ []) :
    (centres X (h ++ [a])).worlds ⊆ (centres X h).worlds := by
  intro w hw
  obtain ⟨s, hs⟩ := Evidence.mem_worlds.1 hw
  rw [centres, Finset.mem_filter] at hs
  obtain ⟨p, hp, hr⟩ := exists_recall_of_recall_append X hc hh hs.1 hs.2
  exact Evidence.mem_worlds.2 ⟨p, Finset.mem_filter.2 ⟨hp, hr⟩⟩

/-- **Theorem 4.2.** With stages closed under memory and a positive prior, the HT credence in a
run-based event after one more observation is the earlier HT credence conditioned on the worlds
still open: updating proceeds by conditioning. -/
theorem htCred_append_singleton [DecidableEq W] (hπ : ∀ w, 0 < X.prior w) (hc : MemClosed X)
    {h : List α} (hh : h ≠ []) (a : α) (E : Finset W) :
    htCred X E (h ++ [a]) =
      htCred X (E ∩ (centres X (h ++ [a])).worlds) h /
        htCred X (centres X (h ++ [a])).worlds h := by
  have hsub := worlds_centres_append_subset X (a := a) hc hh
  rw [htCred, htCred, htCred, Finset.sum_div,
    ← Finset.sum_subset (Finset.inter_subset_left : E ∩ (centres X (h ++ [a])).worlds ⊆ E)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    exact ht_world_of_worlds_subset hπ hsub (Finset.mem_inter.1 hw).2
  · intro w hE hw
    rw [ht_world, ite_eq_right fun hn => hw (Finset.mem_inter.2 ⟨hE, Evidence.mem_worlds.2 hn⟩)]

/-- **Theorem 4.3 / Corollary 4.4 for histories.** If every world through `h` continues, and
continues with one observation only, the HT credence at `h` is the mixture of the HT credences
at the continuations `h ++ [a]`, weighted by the present credence of their worlds. -/
theorem htCred_reflection [Fintype α] (hπ : ∀ w, 0 < X.prior w) (hc : MemClosed X) {h : List α}
    (hh : h ≠ [])
    (hpart : ∀ w ∈ (centres X h).worlds, ∃! a, w ∈ (centres X (h ++ [a])).worlds)
    (E : Finset W) :
    htCred X E h = ∑ a, htCred X (centres X (h ++ [a])).worlds h * htCred X E (h ++ [a]) := by
  simp only [htCred]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact ht_reflection hπ (fun a => worlds_centres_append_subset X hc hh) hpart w

end General

/-! ## Sleeping Beauty: the system `R₁` with a coin of bias `θ` -/

section Beauty

open ElgaLewis

variable (θ : ℚ)

/-- The information sets of Lewis's experiment: Sunday, waking, told. -/
theorem centres_lewis (c : Coin) :
    centres (lewisExp θ) hSun c = {.sun} ∧
      centres (lewisExp θ) hWake c =
        (match c with
          | .H => {.monWake}
          | .T => {.monWake, .tueWake}) ∧
      centres (lewisExp θ) hTold c = {.monTold} := by
  refine ⟨?_, ?_, ?_⟩
  · change (ElgaLewis.stages c).filter (fun s => (memLineage.chain s).map ElgaLewis.obs = hSun) = _
    cases c <;> decide
  · change (ElgaLewis.stages c).filter (fun s => (memLineage.chain s).map ElgaLewis.obs = hWake) = _
    cases c <;> decide
  · change (ElgaLewis.stages c).filter (fun s => (memLineage.chain s).map ElgaLewis.obs = hTold) = _
    cases c <;> decide

/-- Sunday and "told" are synchronous; waking is not. -/
theorem sync_lewis :
    (centres (lewisExp θ) hSun).Sync ∧ (centres (lewisExp θ) hTold).Sync ∧
      ¬ (centres (lewisExp θ) hWake).Sync := by
  refine ⟨fun c => ?_, fun c => ?_, fun h => ?_⟩
  · rw [(centres_lewis θ c).1]; simp
  · rw [(centres_lewis θ c).2.2]; simp
  · have := h .T
    rw [(centres_lewis θ .T).2.1] at this
    revert this; decide

theorem memClosed_lewis : MemClosed (lewisExp θ) := by
  intro c s p hs hp
  change s ∈ ElgaLewis.stages c at hs
  change memLineage.parent s = some p at hp
  change p ∈ ElgaLewis.stages c
  cases c <;> cases s <;> simp_all [memLineage, ElgaLewis.stages]

private theorem worlds_lewis (h : List Obs)
    (hh : ∀ c, (centres (lewisExp θ) h c).Nonempty) : (centres (lewisExp θ) h).worlds = univ := by
  ext c; simp [hh c]

/-- **The HT approach in Sleeping Beauty**: the chance of heads on Sunday, on waking, and after
"it is Monday". -/
theorem htCred_lewis :
    htCred (lewisExp θ) {.H} hSun = θ ∧ htCred (lewisExp θ) {.H} hWake = θ ∧
      htCred (lewisExp θ) {.H} hTold = θ := by
  have key : ∀ h : List Obs, (∀ c, (centres (lewisExp θ) h c).Nonempty) →
      htCred (lewisExp θ) {.H} h = θ := by
    intro h hh
    rw [htCred, Finset.sum_singleton, ht_world, ite_eq_left (hh _), htMass, worlds_lewis θ h hh,
      Coin.sum_eq]
    simp only [prior_heads, prior_tails]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  refine ⟨key _ fun c => ?_, key _ fun c => ?_, key _ fun c => ?_⟩
  · rw [(centres_lewis θ c).1]; simp
  · rw [(centres_lewis θ c).2.1]; cases c <;> simp
  · rw [(centres_lewis θ c).2.2]; simp

/-- **The Elga approach in Sleeping Beauty**: `θ`, then `θ / (2 - θ)` on waking ("this forces the
probability of `(r₁, 1)` to be `β / (2 - β)`"), then `θ` again. -/
theorem elgaCred_lewis :
    elgaCred (lewisExp θ) {.H} hSun = θ ∧ elgaCred (lewisExp θ) {.H} hWake = θ / (2 - θ) ∧
      elgaCred (lewisExp θ) {.H} hTold = θ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_lewis θ .H).1, (centres_lewis θ .T).1]
    simp only [prior_heads, prior_tails, Finset.card_singleton, Nat.cast_one, mul_one]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_lewis θ .H).2.1, (centres_lewis θ .T).2.1]
    simp only [prior_heads, prior_tails, Finset.card_singleton, Nat.cast_one, mul_one]
    rw [show ((({.monWake, .tueWake} : Finset Stage).card : ℕ) : ℚ) = 2 by
      rw [Finset.card_pair (by decide)]; norm_num]
    congr 1; ring
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_lewis θ .H).2.2, (centres_lewis θ .T).2.2]
    simp only [prior_heads, prior_tails, Finset.card_singleton, Nat.cast_one, mul_one]
    rw [show θ + (1 - θ) = 1 by ring, div_one]

/-- **The Elga approach violates the Sure-Thing Principle and Reflection.** Waking is the only
continuation of Sunday in both worlds, yet the credence in heads at waking is not the Sunday
credence. ("Using the Elga approach, the probability of heads changes from 1/2 to 1/3 between
time 0 and time 1, no matter what.") -/
theorem elga_sureThing_fails (h0 : 0 < θ) (h1 : θ < 1) :
    (centres (lewisExp θ) (hSun ++ [.wake])).worlds = (centres (lewisExp θ) hSun).worlds ∧
      elgaCred (lewisExp θ) {.H} (hSun ++ [.wake]) ≠ elgaCred (lewisExp θ) {.H} hSun := by
  refine ⟨?_, ?_⟩
  · rw [worlds_lewis θ hSun fun c => by rw [(centres_lewis θ c).1]; simp]
    exact worlds_lewis θ hWake fun c => by rw [(centres_lewis θ c).2.1]; cases c <;> simp
  · change elgaCred (lewisExp θ) {.H} hWake ≠ _
    rw [(elgaCred_lewis θ).1, (elgaCred_lewis θ).2.1]
    intro h
    rw [div_eq_iff (by linarith)] at h
    nlinarith

/-- The HT approach obeys Theorem 4.2 there: nothing is learned about the runs, and the
credence stays. -/
theorem htCred_lewis_wake (h0 : 0 < θ) (h1 : θ < 1) (E : Finset Coin) :
    htCred (lewisExp θ) E (hSun ++ [.wake]) =
      htCred (lewisExp θ) (E ∩ (centres (lewisExp θ) (hSun ++ [.wake])).worlds) hSun /
        htCred (lewisExp θ) (centres (lewisExp θ) (hSun ++ [.wake])).worlds hSun :=
  htCred_append_singleton (lewisExp θ)
    (fun c => by cases c <;> simp only [lewisExp] <;> linarith) (memClosed_lewis θ)
    (h := hSun) (by simp) .wake E

/-- **Theorem 4.3 in Sleeping Beauty** (the hypotheses hold): waking is the one continuation of
Sunday, so the HT credence on Sunday is the mixture, with weight one, of the HT credence on
waking. -/
theorem htCred_reflection_lewis (h0 : 0 < θ) (h1 : θ < 1) (E : Finset Coin) :
    htCred (lewisExp θ) E hSun =
      ∑ a, htCred (lewisExp θ) (centres (lewisExp θ) (hSun ++ [a])).worlds hSun *
        htCred (lewisExp θ) E (hSun ++ [a]) := by
  have hne : ∀ (a : Obs) (c : Coin),
      (centres (lewisExp θ) (hSun ++ [a]) c).Nonempty ↔ a = .wake := by
    intro a c
    change ((ElgaLewis.stages c).filter
      (fun s => (memLineage.chain s).map ElgaLewis.obs = hSun ++ [a])).Nonempty ↔ _
    cases a <;> cases c <;> decide
  refine htCred_reflection (lewisExp θ)
    (fun c => by cases c <;> simp only [lewisExp] <;> linarith) (memClosed_lewis θ)
    (h := hSun) (by simp) (fun c _ => ⟨.wake, ?_, fun a ha => ?_⟩) E
  · exact Evidence.mem_worlds.2 ((hne _ c).2 rfl)
  · exact (hne a c).1 (Evidence.mem_worlds.1 ha)

/-- Halpern's amplified example: heads has probability `.99`, one awakening on heads and `9900`
on tails. The Elga approach makes tails `100/101 ≈ .99` on waking. -/
example : (1 / 100 * 9900 : ℚ) / (99 / 100 * 1 + 1 / 100 * 9900) = 100 / 101 := by norm_num

end Beauty

/-! ## The hypothesis of Theorem 4.2 is needed -/

section Counterexample

/-- A two-world experiment whose stages are not closed under memory: in world `true` the stage
`1` continues the memories of stage `0`, which is not a stage of that world. -/
def gapExp : Experiment Bool (Fin 2) Unit where
  prior _ := 1 / 2
  stages b := if b then {1} else {0}
  body _ := ⟨fun s => if s = 1 then some 0 else none, fun s => s, by
    intro s p h; split_ifs at h with hs; · cases h; subst hs; decide⟩
  memory _ := ⟨fun s => if s = 1 then some 0 else none, fun s => s, by
    intro s p h; split_ifs at h with hs; · cases h; subst hs; decide⟩
  obs _ _ := ()

/-- **Without `MemClosed` the conclusion of Theorem 4.2 fails**: a world is open after
`[(), ()]` that was not open after `[()]`, so the later credence is not a conditioning of the
earlier one. -/
theorem not_memClosed_counterexample :
    ¬ MemClosed gapExp ∧
      htCred gapExp {true} ([()] ++ [()]) = 1 ∧ htCred gapExp {true} [()] = 0 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h true 1 0 (by decide) (by decide)
    revert this; decide
  · rw [htCred, Finset.sum_singleton, ht_world, htMass]
    have e : ∀ b, centres gapExp ([()] ++ [()]) b = if b then {1} else ∅ := by decide
    have hw : (centres gapExp ([()] ++ [()])).worlds = {true} := by
      ext b; rw [Evidence.mem_worlds, e]; cases b <;> simp
    rw [hw, e, Finset.sum_singleton]
    simp [gapExp]
  · rw [htCred, Finset.sum_singleton, ht_world]
    have e : centres gapExp [()] true = ∅ := by decide
    rw [e]; simp

end Counterexample

/-! ## The system `R₂`: learning that it is Monday -/

section R2

/-- The prior of `R₂`: the coin has chance `θ` of heads, and independently Beauty is told on
Monday that it is Monday with chance `τ` (the second coordinate). The source's `α` is `τ`, with
`θ = 1/2`: "`r₁` and `r₂` both get probability `(1 − α)/2`, while `r₁*` and `r₂*` both get
probability `α/2`". -/
def r2Prior (θ τ : ℚ) : Coin × Bool → ℚ
  | (.H, false) => θ * (1 - τ)
  | (.T, false) => (1 - θ) * (1 - τ)
  | (.H, true) => θ * τ
  | (.T, true) => (1 - θ) * τ

/-- The information set "awake, not told the day" (`false` is Monday, `true` is Tuesday). It
contains Tuesday of the run `r₂*` in which Beauty was told on Monday and has forgotten. -/
def r2Awake : Evidence (Coin × Bool) Bool
  | (.H, false) => {false}
  | (.T, false) => {false, true}
  | (.H, true) => ∅
  | (.T, true) => {true}

/-- The information set "told that it is Monday". -/
def r2Told : Evidence (Coin × Bool) Bool
  | (_, true) => {false}
  | (_, false) => ∅

private theorem sum_r2 (f : Coin × Bool → ℚ) :
    ∑ w, f w = f (.H, false) + f (.H, true) + (f (.T, false) + f (.T, true)) := by
  rw [Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool, Fintype.sum_bool]
  ring

variable {θ τ : ℚ}

/-- **Learning that it is Monday** gives heads its chance under the HT approach. -/
theorem r2_learn (h0 : 0 < θ) (h1 : θ < 1) (t0 : 0 < τ) :
    (ht (r2Prior θ τ)).world r2Told (.H, true) = θ := by
  rw [ht_world, ite_eq_left (by simp [r2Told]), htMass, Evidence.worlds, Finset.sum_filter,
    sum_r2]
  simp only [r2Told, r2Prior, Finset.not_nonempty_empty, Finset.singleton_nonempty, ite_true,
    ite_false]
  field_simp
  ring

/-- **Given that it is Monday**, in the untold state and with the uniform split, heads has
`2θ / (1 + θ)`: `2/3` for a fair coin. The probability of heads given Monday is not the
probability of heads on learning Monday. -/
theorem r2_given (h0 : 0 < θ) (h1 : θ < 1) (t1 : τ < 1) :
    ht (r2Prior θ τ) r2Awake (.H, false) false /
        (ht (r2Prior θ τ) r2Awake (.H, false) false + ht (r2Prior θ τ) r2Awake (.T, false) false) =
      2 * θ / (1 + θ) := by
  have hV : htMass (r2Prior θ τ) r2Awake = 1 - θ * τ := by
    rw [htMass, Evidence.worlds, Finset.sum_filter, sum_r2]
    simp [r2Awake, r2Prior]
    ring
  have hV0 : (1 : ℚ) - θ * τ ≠ 0 := by nlinarith
  rw [ht_apply _ (by simp [r2Awake]), ht_apply _ (by simp [r2Awake]), hV]
  simp only [r2Awake, r2Prior, Finset.card_singleton, Nat.cast_one,
    Finset.card_pair (show (false : Bool) ≠ true by decide)]
  have : (1 : ℚ) - τ ≠ 0 := by linarith
  have : (1 : ℚ) + θ ≠ 0 := by linarith
  field_simp
  ring

/-- **The untold waking state under the HT approach**: the credence in heads is
`θ (1 - τ) / (1 - θ τ)`. -/
theorem r2_untold :
    (ht (r2Prior θ τ)).world r2Awake (.H, false) + (ht (r2Prior θ τ)).world r2Awake (.H, true) =
      θ * (1 - τ) / (1 - θ * τ) := by
  have hV : htMass (r2Prior θ τ) r2Awake = 1 - θ * τ := by
    rw [htMass, Evidence.worlds, Finset.sum_filter, sum_r2]
    simp [r2Awake, r2Prior]
    ring
  rw [ht_world, ht_world, ite_eq_left (by simp [r2Awake]), ite_eq_right (by simp [r2Awake]),
    hV, add_zero]
  rfl

/-- It is below the chance of heads as soon as being told has positive chance: the source's
"you also ascribe probability 1/2 to heads when you are woken up" holds only for `τ = 0`. -/
theorem r2_untold_lt (h0 : 0 < θ) (h1 : θ < 1) (t0 : 0 < τ) (t1 : τ < 1) :
    θ * (1 - τ) / (1 - θ * τ) < θ := by
  have hV0 : (0 : ℚ) < 1 - θ * τ := by nlinarith
  rw [div_lt_iff₀ hV0]
  nlinarith [mul_pos (mul_pos h0 t0) (sub_pos.2 h1)]

end R2

/-! ## The two books -/

section Books

open Betting

/-- A fair book: both bets have zero expectation at the agent's credences in heads (`p` on
Sunday, `q` at an awakening), and the wallet loses whatever the coin. -/
def FairBook (m : Wallet) (p q : ℚ) (u₀ u₁ : Bet) : Prop :=
  p * u₀ .H + (1 - p) * u₀ .T = 0 ∧ q * u₁ .H + (1 - q) * u₁ .T = 0 ∧
    utility m u₀ u₁ .H < 0 ∧ utility m u₀ u₁ .T < 0

/-- **Hitchcock's book as Halpern states it**: Sunday, pay `15` for `30` on tails; at each
awakening, pay `10` for `20` on heads. Paid at every awakening, it takes `5` from the waking
halfer whatever the coin. -/
theorem hitchcock_fairBook :
    FairBook Wallet.oneBody (1 / 2) (1 / 2)
      (fun c => match c with | .H => -15 | .T => 15)
      (fun c => match c with | .H => 10 | .T => -10) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [utility, Wallet.oneBody]

/-- **Halpern's book**: Sunday, pay `15` for `30` on heads; at each awakening, pay `20` for `30`
on tails, "with the understanding that the bet pays off only once in each trial". The second
bet is fair to an agent who gives tails `2/3` on waking, and she loses `5` whatever the coin. -/
theorem halpern_book :
    FairBook Wallet.selfish (1 / 2) (1 / 3)
      (fun c => match c with | .H => 15 | .T => -15)
      (fun c => match c with | .H => -20 | .T => 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [utility, Wallet.selfish]

/-- Neither book works in the other accounting: paid once per trial, Hitchcock's bets leave the
halfer even on tails; paid at every awakening, Halpern's leave the thirder ahead on tails. -/
theorem books_do_not_transfer :
    ¬ FairBook Wallet.selfish (1 / 2) (1 / 2)
        (fun c => match c with | .H => -15 | .T => 15)
        (fun c => match c with | .H => 10 | .T => -10) ∧
      ¬ FairBook Wallet.oneBody (1 / 2) (1 / 3)
        (fun c => match c with | .H => 15 | .T => -15)
        (fun c => match c with | .H => -20 | .T => 10) := by
  constructor <;> rintro ⟨-, -, -, h⟩ <;> norm_num [utility, Wallet.selfish, Wallet.oneBody] at h

end Books

end SOA.Papers.Halpern
