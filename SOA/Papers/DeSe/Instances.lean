import Mathlib.Algebra.Order.Archimedean.Basic
import SOA.Papers.DeSe.Tagging
import SOA.Problems.ElgaLewis
import SOA.Problems.Betting

set_option autoImplicit false

/-!
# Self-locating credence: the papers, as instances of `DeSe.Rules`

The general theory is in `SOA.Papers.DeSe.Rules` (centred conditionalization, the HT and Elga
approaches, the Relevance-Limiting Thesis, the synchronous case, and the characterisations
`world_eq_elga_of_CC_of_sync`, `world_eq_ht_of_RL_of_sync`, `not_CC_sync_RL`) and
`SOA.Papers.DeSe.Tagging` (devices that tag awakenings). This file checks five papers against
it, one section each, keeping their namespaces:

* `SOA.Papers.Halpern`: Halpern (2005), asynchrony; Lemma 3.1, Theorems 4.2 and 4.3 for
  histories; the slip in `R₂` (`r2_untold`).
* `SOA.Papers.Dorr`: Dorr (2002), the pentad and the variant.
* `SOA.Papers.Titelbaum`: Titelbaum (2008), Limited Conditionalization and Technicolor Beauty.
* `SOA.Papers.Meacham`: Meacham (2008), compartmentalized conditionalization; the extreme
  limits.
* `SOA.Papers.Bostrom.Hybrid`: Bostrom (2007), the hybrid model; the slip in note 13
  (`highRoller_source`).

Each section keeps its paper's fidelity notes. Most results are finite-model arithmetic or
one-line applications of the general theorems; the twins of earlier versions (Titelbaum's
`lt_of_LC`, which is `Dorr.pentad`; Halpern's `elgaCred_eq_htCred_iff`, which is
`DeSe.elga_world_eq_ht_world_iff`) are gone.
-/

/-!
## Halpern (2005): conditioning and Reflection in asynchronous systems

J. Y. Halpern, *Sleeping Beauty reconsidered: conditioning and reflection in asynchronous
systems*, Oxford Studies in Epistemology 1 (2005) 111–142,
doi:10.1093/oso/9780199285891.003.0005; read in the arXiv version cs/0410050
(`source/dese/halpern2005.pdf`). The common objects are in `SOA/Papers/DeSe/Rules.lean`.

### Halpern's systems and the temporal model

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

### Main results

* **Lemma 3.1** is `DeSe.elga_world_eq_ht_world_iff` applied to `centres X h`: the two approaches
  agree at `h` iff all worlds through `h` have the same number of stages remembering `h`; in
  particular whenever the information set is synchronous (`elgaCred_eq_htCred_of_sync`),
  whatever was erased.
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

### Fidelity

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
  fails for the HT approach (`Titelbaum.ht_sureThing_fails`, below).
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

### References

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

/-- **In the synchronous case there is one answer**, whatever has been forgotten. -/
theorem elgaCred_eq_htCred_of_sync (hπ : ∀ w, 0 < X.prior w) {h : List α}
    (hs : (centres X h).Sync) (E : Finset W) : elgaCred X E h = htCred X E h :=
  Finset.sum_congr rfl fun w _ => (elga_world_eq_ht_world_iff hπ).2 hs.uniform w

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

/-!
## Dorr (2002): in defence of Elga

C. Dorr, *Sleeping Beauty: in defence of Elga*, Analysis 62 (2002) 292–296,
doi:10.1093/analys/62.4.292 (`source/dese/dorr2002.pdf`).

### The paper

1. Five claims that "seem very plausible" and are "mutually inconsistent, given the probability
   calculus": (1) `P(HEADS) = 1/2`, (2) `P₊(HEADS) = 1/2`, (3) `P₊(HEADS) = P(HEADS | MONDAY)`,
   (4) `P(HEADS | not-MONDAY) = 0`, (5) `0 < P(MONDAY) < 1`. "Elga advocates giving up (1) …
   Lewis advocates giving up (2)."
2. A variant. Beauty is woken on Monday and on Tuesday whatever the coin. On tails Monday's
   memories are destroyed as before; on heads a weaker drug "merely delays the onset of
   memories from the previous day": the first minute of Tuesday is like Monday, and then "the
   memories of Monday's awakening will come flooding back". Immediately on waking (`Q₋`) the
   four hypotheses `H1, H2, T1, T2` get `1/4` each; after a minute without memories (`Q`) she
   conditionalizes on the negation of `H2`, so `Q(HEADS) = 1/3`.
3. The difference between the variant after a minute and the original on waking "seems utterly
   immaterial", so `P(HEADS) = 1/3` in the original.

### Main results

* `pentad`: the inconsistency, for a regular centred credence and any common value of (1) and
  (2): `P(HEADS) < P(HEADS | MONDAY)`.
* `dorrExp θ`: the variant as a temporal experiment. `centres_dorr`: its information sets.
  `uniform_Qminus`: at `Q₋` every world has two awakenings, so the Elga and HT approaches agree
  (Halpern's Lemma 3.1), and both give heads its chance (`elgaCred_dorr`, `htCred_dorr`).
* `dorr_argument`: **a stream theory that is sure to continue, gives heads its chance at `Q₋`
  and is indifferent between the days, gives `θ / (2 - θ)` at `Q`.** The conditionalization on
  "not `H2`" is the passage to a longer history. `dorr_census`: the census bridge, Lewis's rule,
  meets the hypotheses: **in the variant Lewis's rule is a thirder.**
* `htCred_dorr`: the HT approach (Meacham, Bostrom) stays at `θ` after the minute.
* `lewis_not_supervenient`: the last step. The waking state of the original and the state `Q`
  of the variant have the same prior and the same number of awakenings in each world, and the
  census bridge gives `θ` in one and `θ / (2 - θ)` in the other. The Elga and HT approaches are
  functions of the prior and the numbers of awakenings and give the same answer in both
  (`elga_supervenient`, `ht_supervenient`). What Lewis's rule gives up, in exchange for
  conditionalization and (L1), is that the credence depends only on the present evidence.

### Fidelity

* **The pentad.** Proved in centred form: `P` regular on `H1, T1, T2` (this is (4) and (5)), and
  (3) read as `P₊(HEADS) = P(H1) / (P(H1) + P(T1))`. The general form over information sets is
  `DeSe.not_CC_sync_RL`.
* **`Q₋`.** Source: "only one answer to this question is remotely credible:
  `Q₋(H1) = Q₋(H2) = Q₋(T1) = Q₋(T2) = 1/4`". For a coin of chance `θ` the hypothesis of
  `dorr_argument` is `θ/2, θ/2, (1-θ)/2, (1-θ)/2`: calibration and indifference between the
  days. Both are needed: `dorr_argument_needs_indifference` gives a calibrated bridge with
  another answer.
* **The model.** `tue1` on heads remembers `[sunday, wake, flood]`: a lineage has one parent per
  stage, so the returning memories of Monday are an observation (`flood`), not a second
  parent. Only the difference between `flood` and `quiet` is used.
* **The last step** is not a theorem and is not proved. `lewis_not_supervenient` states exactly
  what accepting it rules out. The sorites over weaker and weaker drugs is not formalised.

### References

* C. Dorr, as above.
* A. Elga, *Self-locating belief and the Sleeping Beauty problem*, Analysis 60 (2000) 143–147;
  D. Lewis, *Sleeping Beauty: reply to Elga*, Analysis 61 (2001) 171–176 (`source/canon`).
-/
open Finset

namespace SOA.Papers.Dorr

open SOA.Problems SOA.Papers.DeSe SOA.Papers.Halpern

/-! ## The five claims -/

/-- **Dorr's pentad.** For a regular credence over `H1, T1, T2`, the credence in heads is below
the credence in heads given Monday. So (1) and (2) cannot both be `1/2`, or both be any other
number, given (3), (4) and (5). -/
theorem pentad {P : ElgaLewis.Centre → ℚ} (hpos : ∀ c, 0 < P c)
    (hsum : P .H1 + P .T1 + P .T2 = 1) : P .H1 < P .H1 / (P .H1 + P .T1) := by
  have h1 := hpos .H1
  have h2 := hpos .T1
  have h3 := hpos .T2
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- No regular credence satisfies (1)–(3) with a common value. -/
theorem not_pentad (x : ℚ) :
    ¬ ∃ P : ElgaLewis.Centre → ℚ, (∀ c, 0 < P c) ∧ P .H1 + P .T1 + P .T2 = 1 ∧ P .H1 = x ∧
      P .H1 / (P .H1 + P .T1) = x := by
  rintro ⟨P, hpos, hsum, h1, h2⟩
  have := pentad hpos hsum
  rw [h2, h1] at this
  exact lt_irrefl _ this

/-! ## The variant -/

/-- The stages of the variant. -/
inductive Stage
  /-- Sunday. -/
  | sun
  /-- Monday, the first minute after waking. -/
  | mon0
  /-- Monday, a minute later. -/
  | mon1
  /-- Tuesday, the first minute after waking. -/
  | tue0
  /-- Tuesday, a minute later. -/
  | tue1
  deriving DecidableEq

instance : Fintype Stage :=
  ⟨{.sun, .mon0, .mon1, .tue0, .tue1}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening. -/
  | wake
  /-- A minute has passed and no memories of an earlier awakening have returned. -/
  | quiet
  /-- The memories of Monday come flooding back. -/
  | flood
  deriving DecidableEq

instance : Fintype Obs := ⟨{.sunday, .wake, .quiet, .flood}, by rintro (_ | _ | _ | _) <;> simp⟩

/-- Physical continuity. -/
def bodyLineage : Lineage Stage where
  parent
    | .sun => none
    | .mon0 => some .sun
    | .mon1 => some .mon0
    | .tue0 => some .mon1
    | .tue1 => some .tue0
  rank
    | .sun => 0
    | .mon0 => 1
    | .mon1 => 2
    | .tue0 => 3
    | .tue1 => 4
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- Psychological continuity: on Tuesday she starts from Sunday's memories under either drug. -/
def memLineage : Lineage Stage where
  parent
    | .sun => none
    | .mon0 => some .sun
    | .mon1 => some .mon0
    | .tue0 => some .sun
    | .tue1 => some .tue0
  rank
    | .sun => 0
    | .mon0 => 1
    | .mon1 => 2
    | .tue0 => 3
    | .tue1 => 4
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- What each stage observes: after a minute on Tuesday the weak drug (heads) lets Monday's
memories return. -/
def obs : Coin → Stage → Obs
  | _, .sun => .sunday
  | _, .mon0 => .wake
  | _, .mon1 => .quiet
  | _, .tue0 => .wake
  | .H, .tue1 => .flood
  | .T, .tue1 => .quiet

/-- Dorr's variant with a coin of chance `θ` for heads. -/
def dorrExp (θ : ℚ) : Experiment Coin Stage Obs where
  prior
    | .H => θ
    | .T => 1 - θ
  stages _ := univ
  body _ := bodyLineage
  memory _ := memLineage
  obs := obs

/-- Sunday. -/
abbrev hSun : List Obs := [.sunday]
/-- Just awakened: the time of `Q₋`. -/
abbrev hWake : List Obs := [.sunday, .wake]
/-- A minute later, no memories of Monday: the time of `Q`. -/
abbrev hQuiet : List Obs := [.sunday, .wake, .quiet]

variable (θ : ℚ)

/-- The information sets of the variant. -/
theorem centres_dorr (c : Coin) :
    centres (dorrExp θ) hSun c = {.sun} ∧ centres (dorrExp θ) hWake c = {.mon0, .tue0} ∧
      centres (dorrExp θ) hQuiet c =
        (match c with
          | .H => {.mon1}
          | .T => {.mon1, .tue1}) := by
  refine ⟨?_, ?_, ?_⟩
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hSun) = _
    cases c <;> decide
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hWake) = _
    cases c <;> decide
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hQuiet) = _
    cases c <;> decide

/-- **At `Q₋` every world has two awakenings.** -/
theorem uniform_Qminus : (centres (dorrExp θ) hWake).Uniform := by
  intro c _ c' _
  rw [(centres_dorr θ c).2.1, (centres_dorr θ c').2.1]

/-- **The Elga approach in the variant**: `θ` at `Q₋`, `θ / (2 - θ)` at `Q`. -/
theorem elgaCred_dorr :
    elgaCred (dorrExp θ) {.H} hWake = θ ∧ elgaCred (dorrExp θ) {.H} hQuiet = θ / (2 - θ) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  refine ⟨?_, ?_⟩
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_dorr θ .H).2.1, (centres_dorr θ .T).2.1, p1, p2,
      Finset.card_pair (by decide)]
    push_cast
    rw [show θ * 2 + (1 - θ) * 2 = 2 by ring]
    ring
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_dorr θ .H).2.2, (centres_dorr θ .T).2.2, p1, p2]
    simp only [Finset.card_singleton, Finset.card_pair (show Stage.mon1 ≠ Stage.tue1 by decide)]
    push_cast
    congr 1 <;> ring

/-- **The HT approach in the variant**: `θ` at `Q₋` and still `θ` at `Q`. -/
theorem htCred_dorr :
    htCred (dorrExp θ) {.H} hWake = θ ∧ htCred (dorrExp θ) {.H} hQuiet = θ := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have key : ∀ h : List Obs, (∀ c, (centres (dorrExp θ) h c).Nonempty) →
      htCred (dorrExp θ) {.H} h = θ := by
    intro h hh
    have hw : (centres (dorrExp θ) h).worlds = univ := by ext c; simp [hh c]
    rw [htCred, Finset.sum_singleton, ht_world, ite_eq_left (hh _), htMass, hw, Coin.sum_eq,
      p1, p2, show θ + (1 - θ) = 1 by ring, div_one]
  refine ⟨key _ fun c => ?_, key _ fun c => ?_⟩
  · rw [(centres_dorr θ c).2.1]; simp
  · rw [(centres_dorr θ c).2.2]; cases c <;> simp

/-! ### Stream theories on the variant -/

theorem threads_memory (c : Coin) :
    threads (dorrExp θ) (dorrExp θ).memory c = {.mon1, .tue1} := by
  change memLineage.leaves univ = _
  decide

theorem stream_memory :
    (∀ c, stream (dorrExp θ) (dorrExp θ).memory c .mon1 = hQuiet) ∧
      stream (dorrExp θ) (dorrExp θ).memory .H .tue1 = [.sunday, .wake, .flood] ∧
      stream (dorrExp θ) (dorrExp θ).memory .T .tue1 = hQuiet :=
  ⟨fun c => by cases c <;> rfl, rfl, rfl⟩

/-- The weights of a bridge on the four hypotheses `H1, H2, T1, T2`. -/
abbrev wH1 (b : Bridge Coin Stage) : ℚ := b.sel .H .mon1
/-- The weight of `H2`. -/
abbrev wH2 (b : Bridge Coin Stage) : ℚ := b.sel .H .tue1
/-- The weight of `T1`. -/
abbrev wT1 (b : Bridge Coin Stage) : ℚ := b.sel .T .mon1
/-- The weight of `T2`. -/
abbrev wT2 (b : Bridge Coin Stage) : ℚ := b.sel .T .tue1

theorem cred_wake (b : Bridge Coin Stage) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake =
      θ * (wH1 b + wH2 b) / (θ * (wH1 b + wH2 b) + (1 - θ) * (wT1 b + wT2 b)) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have q1 : hWake <+: hQuiet := by decide
  have q2 : hWake <+: [Obs.sunday, .wake, .flood] := by decide
  obtain ⟨s1, s2, s3⟩ := stream_memory θ
  rw [cred, rho, rho, Finset.sum_singleton, Coin.sum_eq, threads_memory, threads_memory,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), s1, s1, s2, s3, p1, p2,
    ite_eq_left q1, ite_eq_left q2, ite_eq_left q1, ite_eq_left q1]

theorem cred_quiet (b : Bridge Coin Stage) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet =
      θ * wH1 b / (θ * wH1 b + (1 - θ) * (wT1 b + wT2 b)) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have q1 : hQuiet <+: hQuiet := by decide
  have q2 : ¬ hQuiet <+: [Obs.sunday, .wake, .flood] := by decide
  obtain ⟨s1, s2, s3⟩ := stream_memory θ
  rw [cred, rho, rho, Finset.sum_singleton, Coin.sum_eq, threads_memory, threads_memory,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), s1, s1, s2, s3, p1, p2,
    ite_eq_left q1, ite_eq_right q2, add_zero, ite_eq_left q1, ite_eq_left q1]

variable {θ}

/-- **Dorr's argument.** A bridge on the variant that gives positive weight to the four
hypotheses, is indifferent between the days in each world, and gives heads its chance at `Q₋`,
gives heads `θ / (2 - θ)` at `Q`: `1/3` for a fair coin. -/
theorem dorr_argument (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage}
    (hb : b.PosOn (dorrExp θ) (dorrExp θ).memory) (indH : wH1 b = wH2 b) (indT : wT1 b = wT2 b)
    (cal : cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake = θ) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet = θ / (2 - θ) := by
  have a1 : 0 < wH1 b := hb .H .mon1 (by rw [threads_memory]; simp)
  have a3 : 0 < wT1 b := hb .T .mon1 (by rw [threads_memory]; simp)
  have h1' : 0 < 1 - θ := by linarith
  rw [cred_wake, ← indH, ← indT, div_eq_iff (by positivity)] at cal
  have e : wH1 b = wT1 b := by
    have : θ * (1 - θ) * (wH1 b - wT1 b) = 0 := by linear_combination (1 / 2 : ℚ) * cal
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos h0 h1').ne'
    · linarith
  rw [cred_quiet, ← indT, e, div_eq_div_iff (by positivity) (by linarith)]
  ring

/-- **In the variant Lewis's rule is a thirder.** The census bridge satisfies the hypotheses of
`dorr_argument`: heads has its chance on Sunday and at `Q₋`, and `θ / (2 - θ)` at `Q`. -/
theorem dorr_census (h0 : 0 < θ) (h1 : θ < 1) :
    cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hWake = θ ∧
      cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hQuiet =
        θ / (2 - θ) := by
  have hs : ∀ c t, (census (dorrExp θ) (dorrExp θ).memory).sel c t = 1 / 2 := fun c t => by
    simp only [census, threads_memory]
    rw [Finset.card_pair (by decide)]; norm_num
  have cal : cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory)
      {.H} hWake = θ := by
    rw [cred_wake]; simp only [wH1, wH2, wT1, wT2, hs]
    rw [div_eq_iff (by norm_num)]; ring
  exact ⟨cal, dorr_argument h0 h1 (fun c t _ => by rw [hs]; norm_num)
    (by simp only [wH1, wH2, hs]) (by simp only [wT1, wT2, hs]) cal⟩

/-- **Indifference between the days is needed**: a bridge calibrated at `Q₋` that weighs `H2`
three times `H1` gives heads `θ / (4 - 3θ)` at `Q`, not `θ / (2 - θ)`. -/
theorem dorr_argument_needs_indifference (h0 : 0 < θ) (h1 : θ < 1) :
    let b : Bridge Coin Stage := ⟨fun c s =>
      match c, s with
      | .H, .mon1 => 1 / 2
      | .H, .tue1 => 3 / 2
      | _, _ => 1⟩
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake = θ ∧
      cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet = θ / (4 - 3 * θ) ∧
      θ / (4 - 3 * θ) ≠ θ / (2 - θ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cred_wake]; simp only [wH1, wH2, wT1, wT2]
    rw [show θ * (1 / 2 + 3 / 2) + (1 - θ) * (1 + 1) = 2 by ring]; ring
  · rw [cred_quiet]; simp only [wH1, wT1, wT2]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  · rw [Ne, div_eq_div_iff (by linarith) (by linarith)]
    intro h
    have : θ * (1 - θ) = 0 := by linear_combination (-1 / 2 : ℚ) * h
    exact (mul_pos h0 (by linarith)).ne' this

/-! ### The last step: does the credence depend on the present evidence only? -/

open ElgaLewis in
/-- The state `Q` of the variant and the waking state of the original have the same number of
awakenings in each world, and the same prior. -/
theorem stageCount_eq (c : Coin) :
    stageCount (dorrExp θ) c hQuiet = stageCount (lewisExp θ) c ElgaLewis.hWake ∧
      (dorrExp θ).prior c = (lewisExp θ).prior c := by
  refine ⟨?_, by cases c <;> rfl⟩
  rw [← card_centres, ← card_centres, (centres_dorr θ c).2.2, (centres_lewis θ c).2.1]
  cases c
  · rfl
  · rw [Finset.card_pair (by decide), Finset.card_pair (by decide)]

open ElgaLewis in
/-- The Elga approach gives the two states the same credence. -/
theorem elga_supervenient :
    elgaCred (dorrExp θ) {.H} hQuiet = elgaCred (lewisExp θ) {.H} ElgaLewis.hWake := by
  rw [(elgaCred_dorr θ).2, (elgaCred_lewis θ).2.1]

open ElgaLewis in
/-- The HT approach gives the two states the same credence. -/
theorem ht_supervenient :
    htCred (dorrExp θ) {.H} hQuiet = htCred (lewisExp θ) {.H} ElgaLewis.hWake := by
  rw [(htCred_dorr θ).2, (htCred_lewis θ).2.1]

open ElgaLewis in
/-- **Lewis's rule does not depend on the present evidence only.** The census bridge gives the
state `Q` of the variant `θ / (2 - θ)` and the waking state of the original `θ`, although the
two have the same prior and the same awakenings (`stageCount_eq`). Dorr's premise that the
difference is immaterial is what the rule denies. -/
theorem lewis_not_supervenient (h0 : 0 < θ) (h1 : θ < 1) :
    cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hQuiet ≠
      credRule θ (census (lewisExp θ) (lewisExp θ).memory) {.H} ElgaLewis.hWake := by
  obtain ⟨⟨P, cg⟩, pp, l1, -⟩ := lewis_census θ h0 h1
  rw [(dorr_census h0 h1).2, (lewis_argument h0 cg pp l1).1]
  intro h
  rw [div_eq_iff (by linarith)] at h
  nlinarith

end SOA.Papers.Dorr

/-!
## Titelbaum (2008): the relevance of self-locating beliefs, and Technicolor Beauty

M. G. Titelbaum, *The relevance of self-locating beliefs*, Philosophical Review 117 (2008)
555–606, doi:10.1215/00318108-2008-016 (`source/dese/titelbaum2008.pdf`, the Philosopher's
Annual reprint).

### The framework

A model has a time set, a modeling language `L` and credence functions `P_k` on `L`; `C_k` is
the set of sentences certain at `t_k`. Its diachronic constraint is

> **Limited Conditionalization (LC)**: for `j < k` and `x ∈ L`, if `C_j ⊆ C_k`, then
> `P_k(x) = P_j(x | C_k − C_j)`.

Here a language is the algebra of subsets of a finite set `Ω` of valuations, and a credence
function is its mass function `P : Ω → ℚ`. `Certain P x` says that `x` contains the support of
`P`; `C_j ⊆ C_k` is then `supp P_k ⊆ supp P_j` (`certain_imp_iff`), and conditioning on
`C_k − C_j` is conditioning on the support of `P_k`: `LC P Q`.

The **Proper Expansion Principle** carries verdicts from a model to a model with a larger
language in which every new sentence is, at each time, certainly equivalent to an old one.
Titelbaum uses it to pass from a language with "today" to its **context-insensitive reduction**.
We do not formalise models and their expansions. Its two uses in the paper are represented by
their conclusions: (i) between two times at each of which the agent has a uniquely denoting
context-insensitive expression for "today", her credences about the world are related by (LC)
on the reduced language (`titelbaum_14`, `sunday_to_told`); (ii) in terms of the rules of
`SOA/Papers/DeSe/Rules.lean`, at an information set with one centre per world the credence in
worlds is the prior conditioned on the worlds (`Rule.SyncPrinciple`).

### Main results

* **§2.2.** (LC) from Monday morning to Monday night (model `SB1`) and
  `P₂(Heads) = P₀(Heads)` (model `SB0⁻` with (PEP)) give `P₁(Heads) < P₀(Heads)`, "neither the
  Principal Principle nor any indifference principle was required": this is `Dorr.pentad`.
* `titelbaum_14`, `titelbaum_15`, `titelbaum_16`: **§2.5, Technicolor Beauty**, equations (14),
  (15), (16) from (LC) on the model `TB⁻`.
* `paper_tagging`: the coloured papers are a `DeSe.Tagging` of the awakenings, so the general
  theorem applies: `technicolor_of_sync` (every rule right in the synchronous case gives
  `θ / (2 - θ)` after either colour).
* `ht_technicolor`: **§2.7**: "The HT approach also yields a different answer for the Sleeping
  Beauty Problem than it does for Technicolor Beauty": `θ` before the paper is seen and
  `θ / (2 - θ)` after, whatever its colour (`ht_sureThing_fails`).
* `t05_of_CC_of_sync`: **§2.6**, the argument at `t₀.₅`: a rule that conditionalizes when the
  paper is seen, and is right once it is seen, has the Elga credence before.
* `relevanceLimiting_false`: **the Relevance-Limiting Thesis fails** for every rule on Lewis's
  experiment that conditionalizes and is right in the synchronous case: between Sunday and
  waking no world is eliminated and the credence in heads moves from `θ` to `θ / (2 - θ)`.
  (`DeSe.elga` is such a rule: `DeSe.elga_CC`, `DeSe.elga_sync`.)

### Fidelity

* **(LC).** The antecedent `C_j ⊆ C_k` is kept: `LC P Q` says nothing unless
  `supp Q ⊆ supp P`. Negative test: `not_certain_imp_sleepingIn`, the *Sleeping In* pattern, in
  which a sentence goes from certainty to its negation, has no (LC) verdict.
* **(14).** Source: `P₁(Heads) = P₀(MonRed | Heads) P₀(Heads) /
  (P₀(MonRed | Heads) P₀(Heads) + 1 − P₀(Heads))`. Proved for every `P₀` on the four valuations
  of `Heads`, `MonRed` with `P₀(Heads) > 0`, from (LC) with the gained certainty set
  `UpRed & (Heads ⊃ MonRed)` of Table 11, `UpRed` being `∼Heads ∨ MonRed` by the model's
  extrasystematic constraints (4) and (6). **(15)** `P₁(Heads) < P₀(Heads)`: the source's "both
  these degrees of belief are nonextreme" is `0 < P₀(Heads ∧ ∼MonRed)` and `0 < P₀(∼Heads)`;
  both are needed (if Monday is certainly the red paper day nothing is learned).
  **(16)** `1/3` for independent fair coin and die.
* **Generality.** `DeSe.world_tagged_of_sync` covers every information set and every device at a
  uniform rate; a biased die is not such a device, and (14) is proved for it directly.
* **§2.6.** The source argues through the blue-Monday version and the synchronic constraints;
  the rule form is `DeSe.world_eq_elga_of_CC_of_sync` on the tagged system. What it assumes
  beyond the source: that the rule is a function of the information set.
* Excluded: (PEP) as a principle about models; the claim that the paper's addition "does not
  alter the original problem's requirements" is `DeSe.elga_untagged` for Elga's rule and is
  false for the HT rule (`ht_technicolor`), which is the disagreement of §2.7.

### References

* M. G. Titelbaum, as above.
* J. Y. Halpern, *Sleeping Beauty reconsidered*, arXiv:cs/0410050 (the HT approach).
-/
open Finset

namespace SOA.Papers.Titelbaum

open SOA.Problems SOA.Papers.DeSe

/-! ## Limited Conditionalization -/

section LC

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The credence of the sentence `x` (a set of valuations). -/
def pr (P : Ω → ℚ) (x : Finset Ω) : ℚ := ∑ ω ∈ x, P ω

/-- The valuations with positive credence. -/
def supp (P : Ω → ℚ) : Finset Ω := univ.filter fun ω => P ω ≠ 0

/-- The sentence `x` is certain: it contains every valuation of positive credence. -/
def Certain (P : Ω → ℚ) (x : Finset Ω) : Prop := supp P ⊆ x

omit [DecidableEq Ω] in
/-- `C_j ⊆ C_k`: no certainty is lost, iff the later support is inside the earlier one. -/
theorem certain_imp_iff (P Q : Ω → ℚ) :
    (∀ x, Certain P x → Certain Q x) ↔ supp Q ⊆ supp P :=
  ⟨fun h => h _ (Finset.Subset.refl _), fun h _ hx => h.trans hx⟩

/-- **Limited Conditionalization** between an earlier credence `P` and a later one `Q`: if no
certainty is lost, `Q` is `P` conditioned on the certainties gained. -/
def LC (P Q : Ω → ℚ) : Prop :=
  (∀ x, Certain P x → Certain Q x) → ∀ x, pr Q x = pr P (x ∩ supp Q) / pr P (supp Q)

end LC

/-- *Sleeping In*: a sentence that is certain at the earlier time and certainly false at the
later one. The antecedent of (LC) fails, and (LC) is silent. -/
theorem not_certain_imp_sleepingIn :
    let P : Bool → ℚ := fun b => if b then 0 else 1
    let Q : Bool → ℚ := fun b => if b then 1 else 0
    ¬ (∀ x, Certain P x → Certain Q x) ∧ LC P Q := by
  have h : ¬ (∀ x, Certain (fun b : Bool => if b then (0 : ℚ) else 1) x →
      Certain (fun b : Bool => if b then (1 : ℚ) else 0) x) := by
    rw [certain_imp_iff]
    intro hs
    have : true ∈ supp (fun b : Bool => if b then (0 : ℚ) else 1) := hs (by simp [supp])
    simp [supp] at this
  exact ⟨h, fun h' => absurd h' h⟩

/-! ## §2.2: the original problem -/

/-- **Titelbaum's first solution** is Dorr's pentad. `p₀` is the Sunday night credence in heads,
`P` the Monday morning credence over `H1, T1, T2`, `p₂` the Monday night credence in heads.
(LC) on `SB1` gives `p₂ = P(H1 | H1 ∨ T1)`; (LC) on `SB0⁻` and (PEP) give `p₂ = p₀`. If Monday
morning's credence is regular, `P(Heads) < p₀`: the inequality is `Dorr.pentad`. -/
example {P : ElgaLewis.Centre → ℚ} {p₀ p₂ : ℚ} (hpos : ∀ c, 0 < P c)
    (hsum : P .H1 + P .T1 + P .T2 = 1) (sb1 : p₂ = P .H1 / (P .H1 + P .T1)) (sb0 : p₂ = p₀) :
    P .H1 < p₀ := by
  rw [← sb0, sb1]
  exact Dorr.pentad hpos hsum

/-! ## §2.5: Technicolor Beauty by Limited Conditionalization -/

section TB

/-- The gained certainty set of `TB⁻` (Table 11): `UpRed & (Heads ⊃ MonRed)`. A valuation is a
coin and the truth value of `MonRed`; Beauty awakens on the red paper day unless the coin is
heads and Monday is the blue paper day. -/
def gcs : Finset (Coin × Bool) := {(.H, true), (.T, true), (.T, false)}

/-- The sentence `Heads`. -/
def heads : Finset (Coin × Bool) := {(.H, true), (.H, false)}

variable {P₀ P₁ : Coin × Bool → ℚ}

/-- **Equation (14).** If `P₁` is `P₀` conditioned on the gained certainty set, then
`P₁(Heads) = P₀(MonRed | Heads) P₀(Heads) / (P₀(MonRed | Heads) P₀(Heads) + 1 − P₀(Heads))`. -/
theorem titelbaum_14 (hsum : ∑ ω, P₀ ω = 1) (hH : pr P₀ heads ≠ 0)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) :
    pr P₁ heads =
      P₀ (.H, true) / pr P₀ heads * pr P₀ heads /
        (P₀ (.H, true) / pr P₀ heads * pr P₀ heads + 1 - pr P₀ heads) := by
  have e1 : heads ∩ gcs = {(Coin.H, true)} := by decide
  have e2 : pr P₀ gcs = P₀ (.H, true) + 1 - pr P₀ heads := by
    have : ∑ ω, P₀ ω = P₀ (.H, true) + P₀ (.H, false) + (P₀ (.T, true) + P₀ (.T, false)) := by
      rw [Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool, Fintype.sum_bool]
    rw [pr, pr, gcs, heads, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    linarith
  rw [lc, e1, e2, pr, Finset.sum_singleton, div_mul_cancel₀ _ hH]

/-- **Equation (15).** With `Heads ∧ ∼MonRed` and `∼Heads` both of positive credence on Sunday,
`P₁(Heads) < P₀(Heads)`. -/
theorem titelbaum_15 (hsum : ∑ ω, P₀ ω = 1) (hb : 0 < P₀ (.H, false))
    (hr : 0 < P₀ (.H, true)) (hT : pr P₀ heads < 1)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) : pr P₁ heads < pr P₀ heads := by
  have hh : pr P₀ heads = P₀ (.H, true) + P₀ (.H, false) := by
    rw [pr, heads, Finset.sum_pair (by decide)]
  have hH : pr P₀ heads ≠ 0 := by rw [hh]; positivity
  rw [titelbaum_14 hsum hH lc, div_mul_cancel₀ _ hH, div_lt_iff₀ (by linarith)]
  rw [hh] at hT ⊢
  nlinarith

/-- **Equation (16).** A fair coin and an independent fair die: `P₁(Heads) = 1/3`. -/
theorem titelbaum_16 (h : ∀ ω, P₀ ω = 1 / 4)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) : pr P₁ heads = 1 / 3 := by
  have hsum : ∑ ω, P₀ ω = 1 := by
    rw [Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool, Fintype.sum_bool]
    simp only [h]; norm_num
  have hh : pr P₀ heads = 1 / 2 := by
    rw [pr, heads, Finset.sum_pair (by decide), h, h]; norm_num
  rw [titelbaum_14 hsum (by rw [hh]; norm_num) lc, hh, h]
  norm_num

end TB

/-! ## Technicolor Beauty as a tagging -/

section Paper

/-- The colour of the paper (`true` is red): `t` says that Monday is the red paper day, and
Tuesday gets the other colour. The awakenings are `DeSe.awake` (`false` is Monday). -/
def paperCol : Coin → Bool → Bool → Bool := fun _ t s => xor t s

private theorem card_paper (c : Coin) (t col : Bool) :
    ((awake c).filter fun s => paperCol c t s = col).card =
      match c with
      | .H => if t = col then 1 else 0
      | .T => 1 := by
  revert c t col; decide

/-- The coloured papers are a tagging of the awakenings at rate `1/2`. -/
theorem paper_tagging : Tagging (fun _ : Bool => (1 / 2 : ℚ)) awake paperCol (1 / 2) where
  pos _ := by norm_num
  sum_eq_one := by rw [Fintype.sum_bool]; norm_num
  rate_pos := by norm_num
  inj c t := by
    intro a _ b _ h
    revert h
    cases a <;> cases b <;> cases t <;> simp [paperCol]
  rate c col := by
    rw [Fintype.sum_bool]
    simp only [card_paper, card_awake]
    cases c <;> cases col <;> norm_num

variable {θ : ℚ}

/-- The prior of Technicolor Beauty: a coin of chance `θ` and an independent fair die. -/
abbrev tbPrior (θ : ℚ) : Coin × Bool → ℚ := tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ)

theorem tbPrior_pos (h0 : 0 < θ) (h1 : θ < 1) (x : Coin × Bool) : 0 < tbPrior θ x :=
  mul_pos (coin_pos h0 h1 x.1) (by norm_num)

/-- **Technicolor Beauty, for every rule that is right in the synchronous case**: after either
colour the credence in heads is `θ / (2 - θ)`; `1/3` for a fair coin. -/
theorem technicolor_of_sync {P : Rule (Coin × Bool) Bool} (hP : P.SyncPrinciple (tbPrior θ))
    (c : Bool) : ∑ t, P.world (tagged awake paperCol c) (.H, t) = θ / (2 - θ) := by
  rw [world_tagged_of_sync hP paper_tagging, elga_awake]

/-- **The HT approach on Technicolor Beauty**: `θ` at `t₀.₅`, before the paper is seen, and
`θ / (2 - θ)` after, whichever colour it is. -/
theorem ht_technicolor (c : Bool) :
    ∑ t, (ht (tbPrior θ)).world (untagged awake) (.H, t) = θ ∧
      ∑ t, (ht (tbPrior θ)).world (tagged awake paperCol c) (.H, t) = θ / (2 - θ) :=
  ⟨by rw [ht_untagged paper_tagging.sum_eq_one, ht_awake], technicolor_of_sync (ht_sync _) c⟩

/-- **The HT approach violates the Sure-Thing Principle in Technicolor Beauty.** The two colours
partition what Beauty can see next, and after each the credence in heads is the same number,
which is not her credence before. The run sets of the two colours overlap (the tails runs lie
in both), which is why Halpern's Theorem 4.3 does not apply. -/
theorem ht_sureThing_fails (h0 : 0 < θ) (h1 : θ < 1) :
    (∀ c, ∑ t, (ht (tbPrior θ)).world (tagged awake paperCol c) (.H, t) = θ / (2 - θ)) ∧
      ∑ t, (ht (tbPrior θ)).world (untagged awake) (.H, t) ≠ θ / (2 - θ) ∧
      ∀ t, (Coin.T, t) ∈
        (tagged awake paperCol true).worlds ∩ (tagged awake paperCol false).worlds := by
  refine ⟨fun c => (ht_technicolor c).2, ?_, fun t => ?_⟩
  · rw [(ht_technicolor true).1]
    intro h
    rw [eq_div_iff (by linarith)] at h
    nlinarith
  · rw [Finset.mem_inter, Evidence.mem_worlds, Evidence.mem_worlds]
    revert t; decide

/-- **§2.6, the argument at `t₀.₅`.** A rule on Technicolor Beauty that conditionalizes on what
it sees and is right in the synchronous case has credence `θ / (2 - θ)` in heads before the
paper is seen. -/
theorem t05_of_CC_of_sync (h0 : 0 < θ) (h1 : θ < 1) {P : Rule (Coin × Bool) Bool}
    (hn : P.Nonneg) (h1' : P.Normalized) (hcc : P.CC) (hP : P.SyncPrinciple (tbPrior θ)) :
    ∑ t, P.world (untagged awake) (.H, t) = θ / (2 - θ) := by
  rw [Finset.sum_congr rfl fun t _ =>
    world_eq_elga_of_CC_of_sync (tbPrior_pos h0 h1) hn h1' hcc hP (untagged awake) (.H, t),
    elga_untagged paper_tagging.sum_eq_one, elga_awake]

end Paper

/-! ## The Relevance-Limiting Thesis -/

section RLT

open ElgaLewis Halpern

variable {θ : ℚ}

/-- **The Relevance-Limiting Thesis is false** for every rule on Lewis's experiment that
conditionalizes on centred evidence and is right in the synchronous case. Between Sunday and
waking Beauty "learns only self-locating information": the same worlds are open. Her credence
in heads goes from `θ` to `θ / (2 - θ)`. -/
theorem relevanceLimiting_false (h0 : 0 < θ) (h1 : θ < 1) {P : Rule Coin Stage} (hn : P.Nonneg)
    (h1' : P.Normalized) (hcc : P.CC) (hP : P.SyncPrinciple (lewisExp θ).prior) :
    (centres (lewisExp θ) hWake).worlds = (centres (lewisExp θ) hSun).worlds ∧
      P.world (centres (lewisExp θ) hSun) .H = θ ∧
      P.world (centres (lewisExp θ) hWake) .H = θ / (2 - θ) ∧ ¬ P.RL := by
  have hπ : ∀ c, 0 < (lewisExp θ).prior c := fun c => by
    cases c <;> simp only [lewisExp] <;> linarith
  have e : ∀ h, P.world (centres (lewisExp θ) h) .H = elgaCred (lewisExp θ) {.H} h := fun h => by
    rw [elgaCred, Finset.sum_singleton]
    exact world_eq_elga_of_CC_of_sync hπ hn h1' hcc hP _ _
  have hw : (centres (lewisExp θ) hWake).worlds = (centres (lewisExp θ) hSun).worlds :=
    (elga_sureThing_fails θ h0 h1).1
  have a := (e hSun).trans (elgaCred_lewis θ).1
  have b := (e hWake).trans (elgaCred_lewis θ).2.1
  refine ⟨hw, a, b, fun hrl => ?_⟩
  have := hrl _ _ hw .H
  rw [a, b, div_eq_iff (by linarith)] at this
  nlinarith

end RLT

end SOA.Papers.Titelbaum

/-!
## Meacham (2008): compartmentalized conditionalization

C. J. G. Meacham, *Sleeping Beauty and the dynamics of de se beliefs*, Philosophical Studies 138
(2008) 245–269, doi:10.1007/s11098-006-9036-1 (`source/dese/meacham2008.pdf`, the author's
version). The rules are in `SOA/Papers/DeSe/Rules.lean`:

* `DeSe.cc hp`, **centered conditionalization**: "take your hypothetical priors in centered
  worlds, set the credence in every centered world incompatible with your evidence to 0, and
  then normalize the credences in the remaining doxastic alternatives".
* `DeSe.comp π hp`, **compartmentalized conditionalization**: "you use hp-conditionalization to
  assign your credence in worlds, and then you divide your credence in each world among its
  centered worlds in proportion to your centered world's priors". The prior of a world is "the
  sum of your priors in the centered worlds at that world": `worldPrior hp A`, with `A` the set
  of all centres, and `compHP hp A := comp (worldPrior hp A) hp`.

### Main results

* `compHP_top`: with no evidence compartmentalized conditionalization returns the hypothetical
  priors (footnote 11); `ht_top_ne`: the rule that splits a world equally does not.
* `meacham_example`: the two-worlds example of §2 on which the two rules disagree (`1/2` against
  `1/3`). The general statement is `DeSe.not_CC_RL_of_regular`; `dogmatic_CC_RL` shows that it
  needs regularity.
* `comp_RL`: **credences in worlds change only when worlds are gained or lost**, whatever the
  centred priors. `cc_clock`: under centered conditionalization the same change of alternatives
  can move the credence in a world to any value in `(0, 1)`; `cc_continuity`: it does not when
  the priors of the new alternatives keep the ratios of the old ones (the Continuity Principle
  for centered conditionalization).
* §§4–6, the three accounts of Sleeping Beauty as hypothetical-prior rules on
  `ElgaLewis.lewisExp θ`: `elga_account` (`θ / (2 - θ)`, then `θ`), `lewis_account` (`θ`, then
  `2θ / (1 + θ)`), `meacham_account` (`θ`, `θ`, `θ`, the tails credence split in proportion to
  the priors). `lewis_ssa`: Lewis's account is `DeSe.ssa` with the awakenings as reference
  class.
* §4's summary, "how such a belief change affects the subject's credence in that world":
  `alts_elga` (the credence follows the number of alternatives up and down), `alts_ssa` (it
  stays when they increase and falls when they decrease), `alts_ht` (it stays).
* Appendix A, `manyBrains`, `manyBrains_tendsto`; Appendix B, `sadisticScientists`,
  `sadisticScientists_tendsto`; §8, the Up-and-Down case: `upDown_elga`, `upDown_lewis`,
  `upDown_ht`.
* §7, the black and white rooms: `room_tagging`, `room_comp`, `room_elga`, `room_lewis`.

### Fidelity

* **Compartmentalized conditionalization.** The three-step description of §2 is `comp`: step 2
  is the factor `π w / htMass π K`, step 3 the factor `hp w s / ∑ s' ∈ K w, hp w s'`. Proved:
  its world credence is the conditioned prior for every `hp` whose total at the world is not
  zero (`DeSe.comp_world`). Negative test: `ht_top_ne`, the "simpler rule" of footnote 11 that
  Meacham withdrew.
* **Incompatibility** (§2: "centered conditionalization and unmodified hp-conditionalization are
  incompatible"). Source: an example. Proved: the example, and in general that no regular rule
  satisfies both `CC` and `RL` at an information set with two centres in one world and a centre
  in another. Regularity is needed: `dogmatic_CC_RL`.
* **The accounts.** Meacham: "Neither Elga nor Lewis offer an explicit account of the dynamics
  of de se beliefs they endorse", and reconstructs them from (1) centered conditionalization,
  (2) the Principal Principle, (3) Elga's Indifference Principle, (4) a Continuity Principle
  and, for Lewis, (5) the No-Increase Principle. The hypotheses of `elga_account` and
  `lewis_account` are those premises for the stages of `lewisExp`; the Principal Principle is
  used on Sunday only, as the source stresses. Non-vacuity: `elga_account_inst`,
  `lewis_account_inst`.
* **Appendices.** A: `cr_t(D) = (t+1) / (t+1+1/k)` with `k` the prior odds; proved as
  `p (t+1) / (p (t+1) + (1-p))` with `k = p / (1-p)`. B: `cr(D) = 1 / (1 + (n+1)/k)`; proved as
  `p / (p + (1-p)(n+1))`. Both limits are proved in ε-form over `ℚ`. The source destroys the
  brains one at a time; the credence after the last one is the same if they go at once, since
  conditionalizations compose (`DeSe.cc_CC`).
* **Up-and-Down** (§8). Source: "every day at noon the scientists will create `n` brains …, and
  at midnight will destroy `n/2` of them", and on Elga's account the credence in tails "will
  converge to 1", on Lewis's the credence in heads "will converge to 1", on Meacham's the
  credences "will remain 1/2 / 1/2". No proof is given. Proved, with `n = 2a`: after `d` days
  the odds of tails are multiplied by `1 + d a` (Elga), by `(1 + a) / (1 + (d+1) a)` (Lewis: the
  daily factors telescope), by `1` (Meacham). The Lewis recursion `lewisOdds` applies
  No-Increase at noon and conditionalizes at midnight; its daily factor is `alts_ssa`
  (`lewisOdds_step`).
* **Rooms** (§7). Source: after seeing a black room "on Elga's and Lewis' accounts your credences
  will be the same", on compartmentalized conditionalization "your credence in heads/tails will
  become 1/3 / 2/3". Proved for a coin of chance `θ`: `θ / (2 - θ)` (Meacham, Elga) and `θ`
  (Lewis). The device is a `DeSe.Tagging`.
* Excluded: the Many Brains and Varied Brains arguments as arguments about what is
  counterintuitive; the paper's claims about which constraint on priors is "weaker" are
  represented by `comp_RL` (no constraint needed for worlds) against `cc_clock`.

### References

* C. J. G. Meacham, as above.
* A. Elga, *Defeating Dr. Evil with self-locating belief*, Philosophy and Phenomenological
  Research 69 (2004) 383–396 (the Indifference Principle; cited through Meacham, not read).
-/
open Finset

namespace SOA.Papers.Meacham

open SOA.Problems SOA.Papers.DeSe

/-! ## Hypothetical priors -/

section HP

variable {W S : Type*} [Fintype W] [DecidableEq S]

/-- The hypothetical prior of a world: the sum of the priors of its centres. -/
def worldPrior (hp : W → S → ℚ) (A : Evidence W S) (w : W) : ℚ := ∑ s ∈ A w, hp w s

/-- Compartmentalized conditionalization on the hypothetical prior `hp` over the centres `A`. -/
def compHP (hp : W → S → ℚ) (A : Evidence W S) : Rule W S := comp (worldPrior hp A) hp

/-- **With no evidence, compartmentalized conditionalization returns the hypothetical priors**
(footnote 11). -/
theorem compHP_top {hp : W → S → ℚ} {A : Evidence W S} (hpos : ∀ w, ∀ s ∈ A w, 0 < hp w s)
    (hsum : ∑ w, worldPrior hp A w = 1) {w : W} {s : S} (hs : s ∈ A w) :
    compHP hp A A w s = hp w s := by
  have hV : htMass (worldPrior hp A) A = 1 := by
    rw [← hsum, htMass, Evidence.worlds, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · rw [worldPrior, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
  have hw : worldPrior hp A w ≠ 0 := (Finset.sum_pos (hpos w) ⟨s, hs⟩).ne'
  rw [compHP, comp_apply _ _ hs, hV, div_one]
  exact mul_div_cancel₀ _ hw

/-- **The equal-split rule does not return the priors**: one world, two centres with priors
`1/3` and `2/3`; splitting the world equally gives `1/2`. -/
theorem ht_top_ne :
    let hp : Unit → Bool → ℚ := fun _ b => if b then 2 / 3 else 1 / 3
    let A : Evidence Unit Bool := fun _ => {false, true}
    ht (worldPrior hp A) A () false = 1 / 2 ∧ hp () false = 1 / 3 := by
  refine ⟨?_, by simp⟩
  rw [ht_apply _ (by simp)]
  simp [htMass, Evidence.worlds, worldPrior]
  norm_num

/-- **The credence of compartmentalized conditionalization in worlds obeys the Relevance-Limiting
Thesis**, for every positive centred prior: "a subject's credence in worlds … only changes when
she gains or loses doxastic worlds". -/
theorem comp_RL (π : W → ℚ) {hp : W → S → ℚ} (hpos : ∀ w s, 0 < hp w s) : (comp π hp).RL := by
  intro K K' h w
  by_cases hw : (K w).Nonempty
  · have hw' : (K' w).Nonempty := by
      rw [← Evidence.mem_worlds, ← h]; exact Evidence.mem_worlds.2 hw
    rw [comp_world π (Finset.sum_pos (fun s _ => hpos w s) hw).ne',
      comp_world π (Finset.sum_pos (fun s _ => hpos w s) hw').ne', htMass, htMass, h]
  · have hw' : ¬ (K' w).Nonempty := by
      rw [← Evidence.mem_worlds, ← h]; exact fun h' => hw (Evidence.mem_worlds.1 h')
    rw [Rule.world, Rule.world, Finset.not_nonempty_iff_eq_empty.1 hw,
      Finset.not_nonempty_iff_eq_empty.1 hw', Finset.sum_empty, Finset.sum_empty]

end HP

/-! ## The example of §2, and the clock of §3 -/

section Examples

/-- "A subject with just two doxastic worlds, `A` and `B`, with two doxastic alternatives at
each world." -/
def two : Evidence Bool Bool := fun _ => {false, true}

/-- "One of her alternatives at `A` is eliminated." (`A` is `true`.) -/
def twoMinus : Evidence Bool Bool := fun w => if w then {false} else {false, true}

/-- **Meacham's example.** After an alternative at `A` is eliminated, conditionalization on
worlds keeps `1/2` for `A`, and centered conditionalization moves it to `1/3`. -/
theorem meacham_example :
    (ht fun _ : Bool => (1 / 2 : ℚ)).world twoMinus true = 1 / 2 ∧
      (elga fun _ : Bool => (1 / 2 : ℚ)).world twoMinus true = 1 / 3 ∧
      (elga fun _ : Bool => (1 / 2 : ℚ)).world two true = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ht_world, ite_eq_left (by simp [twoMinus]), htMass, Evidence.worlds, Finset.sum_filter,
      Fintype.sum_bool]
    simp [twoMinus]
    norm_num
  · rw [elga_world, elgaMass, Fintype.sum_bool]
    simp [twoMinus]
    norm_num
  · rw [elga_world, elgaMass, Fintype.sum_bool]
    simp [two]
    norm_num

/-- A dogmatic rule on two worlds: all credence on the first open world, and in it on the first
compatible centre. -/
def dogmatic : Rule Bool Bool := fun K w s =>
  if w = (if (K false).Nonempty then false else true) ∧
      s = (if false ∈ K (if (K false).Nonempty then false else true) then false else true) ∧
      s ∈ K w then 1 else 0

/-- **Regularity is needed for the incompatibility**: the dogmatic rule satisfies centered
conditionalization and the Relevance-Limiting Thesis on every information set, `two` included.
It gives three of the four alternatives of `two` credence zero. -/
theorem dogmatic_CC_RL : dogmatic.CC ∧ dogmatic.RL ∧ dogmatic two false true = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Rule.CC Rule.mass dogmatic
    decide +kernel
  · unfold Rule.RL Rule.world dogmatic Evidence.worlds
    decide +kernel
  · decide +kernel

/-- The clock: at 9:00 the alternatives are the centres `false`, at 9:01 the centres `true`. -/
def clock (t : Bool) : Evidence Bool Bool := fun _ => {t}

/-- **Centered conditionalization without a Continuity Principle**: with equal priors in the
9:00 alternatives, the credence in world `A` at 9:01 can be any `x` in `(0, 1)`. -/
theorem cc_clock {x : ℚ} :
    ∃ hp : Bool → Bool → ℚ, hp true false = hp false false ∧
      (cc hp).world (clock false) true = 1 / 2 ∧ (cc hp).world (clock true) true = x := by
  refine ⟨fun w t => if t then (if w then x else 1 - x) else 1, rfl, ?_, ?_⟩
  · rw [cc_world, Fintype.sum_bool]; simp [clock]; norm_num
  · rw [cc_world, Fintype.sum_bool]; simp [clock]

/-- **The Continuity Principle for centered conditionalization**: if the priors of the new
alternatives are a common multiple of the priors of the old ones, the credences in worlds are
carried over. -/
theorem cc_continuity {W S : Type*} [Fintype W] [DecidableEq S] {hp : W → S → ℚ}
    {K K' : Evidence W S} {c : ℚ} (hc : c ≠ 0)
    (h : ∀ w, ∑ s ∈ K' w, hp w s = c * ∑ s ∈ K w, hp w s) (w : W) :
    (cc hp).world K' w = (cc hp).world K w := by
  rw [cc_world, cc_world, h w, Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc]

end Examples

/-! ## The three accounts of Sleeping Beauty -/

section Accounts

open ElgaLewis Halpern

variable {θ : ℚ} {hp : Coin → Stage → ℚ}

private theorem cc_lewis (hp : Coin → Stage → ℚ) (θ : ℚ) :
    (cc hp).world (centres (lewisExp θ) hSun) .H = hp .H .sun / (hp .H .sun + hp .T .sun) ∧
      (cc hp).world (centres (lewisExp θ) hWake) .H =
        hp .H .monWake / (hp .H .monWake + (hp .T .monWake + hp .T .tueWake)) ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H =
        hp .H .monTold / (hp .H .monTold + hp .T .monTold) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).1, (centres_lewis θ .T).1]; simp
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).2.1, (centres_lewis θ .T).2.1,
      Finset.sum_singleton, Finset.sum_pair (by decide)]
  · rw [cc_world, Coin.sum_eq, (centres_lewis θ .H).2.2, (centres_lewis θ .T).2.2]; simp

/-- **Elga's account** (§5): centered conditionalization, the Principal Principle on Sunday,
Elga's Indifference Principle (`ind`) and Elga's Continuity Principle (`c₁`: Monday's
alternatives continue Sunday's; `c₂`: the told alternatives continue Monday's). On waking the
credence in heads is `θ / (2 - θ)`, and after "it is Monday" it is `θ`. -/
theorem elga_account (h0 : 0 < θ) (h1 : θ < 1) (hpos : ∀ c s, 0 < hp c s)
    (pp : (cc hp).world (centres (lewisExp θ) hSun) .H = θ)
    (c₁ : hp .H .monWake * hp .T .sun = hp .T .monWake * hp .H .sun)
    (c₂ : hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake)
    (ind : hp .T .monWake = hp .T .tueWake) :
    (cc hp).world (centres (lewisExp θ) hWake) .H = θ / (2 - θ) ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H = θ := by
  obtain ⟨e1, e2, e3⟩ := cc_lewis hp θ
  have a := hpos .H .sun
  have b := hpos .T .sun
  have x := hpos .H .monWake
  have y := hpos .T .monWake
  have u := hpos .H .monTold
  have v := hpos .T .monTold
  rw [e1, div_eq_iff (by positivity)] at pp
  have k : hp .H .monWake * (1 - θ) = θ * hp .T .monWake := by
    refine mul_right_cancel₀ b.ne' ?_
    linear_combination (1 - θ) * c₁ + hp .T .monWake * pp
  have k' : hp .H .monTold * (1 - θ) = θ * hp .T .monTold := by
    refine mul_right_cancel₀ y.ne' ?_
    linear_combination (1 - θ) * c₂ + hp .T .monTold * k
  refine ⟨?_, ?_⟩
  · rw [e2, ← ind, div_eq_div_iff (by positivity) (by linarith)]
    linear_combination 2 * k
  · rw [e3, div_eq_iff (by positivity)]
    linear_combination k'

/-- **Lewis's account** (§6): centered conditionalization, the Principal Principle on Sunday,
Elga's Indifference Principle, the No-Increase Principle (`noInc`: the new alternative at the
tails world leaves the credence in tails unchanged) and continuity from waking to being told
(`c₂`). On waking the credence in heads is `θ`, and after "it is Monday" it is `2θ / (1 + θ)`. -/
theorem lewis_account (h0 : 0 < θ) (h1 : θ < 1) (hpos : ∀ c s, 0 < hp c s)
    (pp : (cc hp).world (centres (lewisExp θ) hSun) .H = θ)
    (noInc : (cc hp).world (centres (lewisExp θ) hWake) .H =
      (cc hp).world (centres (lewisExp θ) hSun) .H)
    (c₂ : hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake)
    (ind : hp .T .monWake = hp .T .tueWake) :
    (cc hp).world (centres (lewisExp θ) hWake) .H = θ ∧
      (cc hp).world (centres (lewisExp θ) hTold) .H = 2 * θ / (1 + θ) := by
  obtain ⟨-, e2, e3⟩ := cc_lewis hp θ
  have x := hpos .H .monWake
  have y := hpos .T .monWake
  have u := hpos .H .monTold
  have v := hpos .T .monTold
  have hw := noInc.trans pp
  refine ⟨hw, ?_⟩
  rw [e2, ← ind, div_eq_iff (by positivity)] at hw
  have k' : hp .H .monTold * (1 - θ) = 2 * θ * hp .T .monTold := by
    refine mul_right_cancel₀ y.ne' ?_
    linear_combination (1 - θ) * c₂ + hp .T .monTold * hw
  rw [e3, div_eq_div_iff (by positivity) (by linarith)]
  linear_combination k'

/-- **Meacham's account** (§4): compartmentalized conditionalization and the Principal Principle.
The credence in heads is `θ` on Sunday, on waking and after "it is Monday", for every positive
centred prior; on waking the credence in tails is divided between Monday and Tuesday in
proportion to their priors. -/
theorem meacham_account {π : Coin → ℚ} (hH : π .H = θ) (hT : π .T = 1 - θ)
    (hpos : ∀ c s, 0 < hp c s) :
    (comp π hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      (comp π hp).world (centres (lewisExp θ) hWake) .H = θ ∧
      (comp π hp).world (centres (lewisExp θ) hTold) .H = θ ∧
      comp π hp (centres (lewisExp θ) hWake) .T .monWake =
        (1 - θ) * (hp .T .monWake / (hp .T .monWake + hp .T .tueWake)) := by
  have hV : ∀ h : List Obs, (∀ c, (centres (lewisExp θ) h c).Nonempty) →
      htMass π (centres (lewisExp θ) h) = 1 := by
    intro h hh
    have : (centres (lewisExp θ) h).worlds = univ := by ext c; simp [hh c]
    rw [htMass, this, Coin.sum_eq, hH, hT]; ring
  have n1 : ∀ c, (centres (lewisExp θ) hSun c).Nonempty := fun c => by
    rw [(centres_lewis θ c).1]; simp
  have n2 : ∀ c, (centres (lewisExp θ) hWake c).Nonempty := fun c => by
    rw [(centres_lewis θ c).2.1]; cases c <;> simp
  have n3 : ∀ c, (centres (lewisExp θ) hTold c).Nonempty := fun c => by
    rw [(centres_lewis θ c).2.2]; simp
  have key : ∀ h : List Obs, (∀ c, (centres (lewisExp θ) h c).Nonempty) →
      (comp π hp).world (centres (lewisExp θ) h) .H = θ := fun h hh => by
    rw [comp_world π (Finset.sum_pos (fun s _ => hpos .H s) (hh .H)).ne', hV h hh, hH, div_one]
  refine ⟨key _ n1, key _ n2, key _ n3, ?_⟩
  rw [comp_apply _ _ (by rw [(centres_lewis θ .T).2.1]; simp), hV _ n2, hT, div_one,
    (centres_lewis θ .T).2.1, Finset.sum_pair (by decide)]

/-- **Lewis's account as self-sampling with a fixed reference class.** With the awakenings as
reference class, `DeSe.ssa` gives heads `θ` on waking and `2θ / (1 + θ)` on the centred evidence
"it is Monday" (the Monday awakening of each world): the values of `lewis_account` and of
`ElgaLewis.lewis_argument`. -/
theorem lewis_ssa (h0 : 0 < θ) :
    (ssa (lewisExp θ).prior (centres (lewisExp θ) hWake)).world (centres (lewisExp θ) hWake) .H =
        θ ∧
      (ssa (lewisExp θ).prior (centres (lewisExp θ) hWake)).world (fun _ => {.monWake}) .H =
        2 * θ / (1 + θ) := by
  refine ⟨?_, ?_⟩
  · have hw : (centres (lewisExp θ) hWake).worlds = univ := by
      ext c; rw [Evidence.mem_worlds, (centres_lewis θ c).2.1]; cases c <;> simp
    rw [ssa_world_self, ite_eq_left (by rw [(centres_lewis θ .H).2.1]; simp), htMass, hw,
      Coin.sum_eq]
    simp only [prior_heads, prior_tails]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · have hle : (fun _ => {Stage.monWake} : Evidence Coin Stage) ≤ centres (lewisExp θ) hWake := by
      intro c; rw [(centres_lewis θ c).2.1]; cases c <;> simp
    rw [ssa_world _ hle, Coin.sum_eq, (centres_lewis θ .H).2.1, (centres_lewis θ .T).2.1,
      Finset.card_pair (by decide)]
    simp only [prior_heads, prior_tails, Finset.card_singleton, Nat.cast_one, mul_one, div_one]
    rw [div_eq_div_iff (by push_cast; linarith) (by linarith)]
    push_cast
    ring

/-- Hypothetical priors satisfying the premises of Elga's account: every centre of a world gets
the chance of the world. -/
theorem elga_account_inst (h0 : 0 < θ) (h1 : θ < 1) :
    let hp : Coin → Stage → ℚ := fun c _ => (lewisExp θ).prior c
    (∀ c s, 0 < hp c s) ∧ (cc hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      hp .H .monWake * hp .T .sun = hp .T .monWake * hp .H .sun ∧
      hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake ∧
      hp .T .monWake = hp .T .tueWake := by
  refine ⟨fun c s => ?_, ?_, ?_, ?_, rfl⟩
  · cases c <;> simp only [lewisExp] <;> linarith
  · rw [(cc_lewis _ θ).1]; simp only [prior_heads, prior_tails]
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · simp only [prior_heads, prior_tails]; ring
  · simp only [prior_heads, prior_tails]; ring

/-- Hypothetical priors satisfying the premises of Lewis's account: the chance of the world on
Sunday, and afterwards the chance of the world divided among its awakenings. -/
theorem lewis_account_inst (h0 : 0 < θ) (h1 : θ < 1) :
    let hp : Coin → Stage → ℚ := fun c s =>
      match c, s with
      | .T, .monWake => (1 - θ) / 2
      | .T, .monTold => (1 - θ) / 2
      | .T, .tueWake => (1 - θ) / 2
      | .T, .sun => 1 - θ
      | .H, _ => θ
    (∀ c s, 0 < hp c s) ∧ (cc hp).world (centres (lewisExp θ) hSun) .H = θ ∧
      (cc hp).world (centres (lewisExp θ) hWake) .H =
        (cc hp).world (centres (lewisExp θ) hSun) .H ∧
      hp .H .monTold * hp .T .monWake = hp .T .monTold * hp .H .monWake ∧
      hp .T .monWake = hp .T .tueWake := by
  refine ⟨fun c s => ?_, ?_, ?_, ?_, rfl⟩
  · cases c <;> cases s <;> simp only <;> linarith
  · rw [(cc_lewis _ θ).1]; simp only
    rw [show θ + (1 - θ) = 1 by ring, div_one]
  · rw [(cc_lewis _ θ).1, (cc_lewis _ θ).2.1]; simp only
    rw [show θ + ((1 - θ) / 2 + (1 - θ) / 2) = 1 by ring, show θ + (1 - θ) = 1 by ring]
  · simp only; ring

end Accounts

/-! ## Multiplying and destroying alternatives -/

section Alternatives

/-- Two worlds: the strange world `true`, with `m` subjectively indistinguishable alternatives
(you and `m - 1` brains in vats), and the normal world `false`, with one. -/
def alts (m : ℕ) : Evidence Bool ℕ := fun w => if w then Finset.range m else Finset.range 1

/-- The prior: `p` for the strange world. -/
def strange (p : ℚ) : Bool → ℚ := fun w => if w then p else 1 - p

variable {p : ℚ}

theorem alts_le {m M : ℕ} (h : m ≤ M) : alts m ≤ alts M := by
  intro w
  cases w
  · exact le_rfl
  · exact Finset.range_subset_range.2 h

/-- **Elga's account**: the credence in a world goes up and down with its number of
alternatives. -/
theorem alts_elga (p : ℚ) (m : ℕ) :
    (elga (strange p)).world (alts m) true = p * m / (p * m + (1 - p)) := by
  rw [elga_world, elgaMass, Fintype.sum_bool]
  simp [alts, strange]

/-- **Lewis's account**: with the reference class fixed when there were `M` alternatives, the
credence in the world is weighed by the fraction `m / M` that remains. -/
theorem alts_ssa (p : ℚ) {m M : ℕ} (h : m ≤ M) :
    (ssa (strange p) (alts M)).world (alts m) true =
      p * m / M / (p * m / M + (1 - p)) := by
  rw [ssa_world _ (alts_le h), Fintype.sum_bool]
  simp [alts, strange]

/-- No-Increase: on the reference class itself the credence is the prior. -/
theorem alts_ssa_self {M : ℕ} (hM : 0 < M) :
    (ssa (strange p) (alts M)).world (alts M) true = p := by
  have : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [alts_ssa p le_rfl, mul_div_assoc, div_self this, mul_one,
    show p + (1 - p) = 1 by ring, div_one]

/-- **Meacham's account**: the credence does not depend on the number of alternatives. -/
theorem alts_ht (p : ℚ) {m : ℕ} (hm : 0 < m) : (ht (strange p)).world (alts m) true = p := by
  have hw : (alts m).worlds = univ := by
    ext w; cases w <;> simp [alts, hm.ne']
  rw [ht_world, ite_eq_left (by simp [alts, hm.ne']), htMass, hw, Fintype.sum_bool]
  simp [strange]

/-- **Appendix A, the Many Brains Argument.** On Elga's account, with `t + 1` alternatives at the
duplicating world at time `t`, `cr_t(D) = p (t+1) / (p (t+1) + (1 - p))`. -/
theorem manyBrains (p : ℚ) (t : ℕ) :
    (elga (strange p)).world (alts (t + 1)) true = p * (t + 1) / (p * (t + 1) + (1 - p)) := by
  rw [alts_elga]; push_cast; rfl

/-- "Your credence in this hypothesis should be constantly increasing and will converge to 1." -/
theorem manyBrains_tendsto (h0 : 0 < p) (h1 : p < 1) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, 1 - ε < (elga (strange p)).world (alts (t + 1)) true := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((1 - p) / (ε * p))
  refine ⟨T, fun t ht => ?_⟩
  have htq : (T : ℚ) ≤ t := by exact_mod_cast ht
  have hεp : 0 < ε * p := mul_pos hε h0
  rw [div_lt_iff₀ hεp] at hT
  have hd : 0 < p * (t + 1) + (1 - p) := by nlinarith
  rw [manyBrains, lt_div_iff₀ hd]
  nlinarith

/-- **Appendix B, the Sadistic Scientists Argument.** On Lewis's account, after `n` brains are
created (No-Increase) and destroyed again (conditionalization), the credence in the world where
this happens is `p / (p + (1 - p) (n + 1))`. -/
theorem sadisticScientists (p : ℚ) (n : ℕ) :
    (ssa (strange p) (alts (n + 1))).world (alts 1) true = p / (p + (1 - p) * (n + 1)) := by
  rw [alts_ssa p (Nat.succ_le_succ (Nat.zero_le n))]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [div_div, mul_one]
  congr 1
  field_simp

/-- "As each second passes, your credence that you are in such a world will decrease and
converge to 0": in the number `n` of brains. -/
theorem sadisticScientists_tendsto (h0 : 0 < p) (h1 : p < 1) {ε : ℚ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (ssa (strange p) (alts (n + 1))).world (alts 1) true < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (p / (ε * (1 - p)))
  refine ⟨N, fun n hn => ?_⟩
  have hnq : (N : ℚ) ≤ n := by exact_mod_cast hn
  have hε' : 0 < ε * (1 - p) := mul_pos hε (by linarith)
  rw [div_lt_iff₀ hε'] at hN
  have hd : 0 < p + (1 - p) * (n + 1) := by nlinarith
  rw [sadisticScientists, div_lt_iff₀ hd]
  nlinarith

/-! ### The Up-and-Down case

Tails (`true`): every day at noon `2a` brains are created, at midnight `a` of them are destroyed.
At the start of day `d` there are `1 + d a` alternatives at the tails world. -/

/-- **Up-and-Down on Elga's account**: after `d` days the credence in tails is the Elga credence
with `1 + d a` alternatives. -/
theorem upDown_elga (p : ℚ) (a d : ℕ) :
    (elga (strange p)).world (alts (1 + d * a)) true =
      p * (1 + d * a) / (p * (1 + d * a) + (1 - p)) := by
  rw [alts_elga]; push_cast; rfl

/-- "Your credence that the coin came up tails will converge to 1." -/
theorem upDown_elga_tendsto (h0 : 0 < p) (h1 : p < 1) {a : ℕ} (ha : 0 < a) {ε : ℚ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 - ε < (elga (strange p)).world (alts (1 + d * a)) true := by
  obtain ⟨T, hT⟩ := manyBrains_tendsto h0 h1 hε
  refine ⟨T, fun d hd => ?_⟩
  rw [Nat.add_comm]
  exact hT (d * a) (hd.trans (Nat.le_mul_of_pos_right d ha))

/-- **Up-and-Down on Meacham's account**: the credence in tails stays `p`. -/
theorem upDown_ht (p : ℚ) (a d : ℕ) : (ht (strange p)).world (alts (1 + d * a)) true = p :=
  alts_ht p (by omega)

/-- One day on Lewis's account, in odds. At noon the reference class becomes the `M`
alternatives then present and the credence `q` is kept (No-Increase); at midnight `m` remain and
the credence is conditionalized: the odds of the world are multiplied by `m / M`. -/
theorem odds_alts_ssa {q : ℚ} (q0 : 0 < q) (q1 : q < 1) {m M : ℕ} (hm : 0 < m) (h : m ≤ M) :
    (ssa (strange q) (alts M)).world (alts m) true /
        (1 - (ssa (strange q) (alts M)).world (alts m) true) =
      q / (1 - q) * (m / M) := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hMq : (0 : ℚ) < M := by exact_mod_cast hm.trans_le h
  have hA : 0 < q * m / M := by positivity
  have hB : 0 < 1 - q := by linarith
  rw [alts_ssa q h]
  have : 1 - q * m / M / (q * m / M + (1 - q)) = (1 - q) / (q * m / M + (1 - q)) := by
    field_simp; ring
  rw [this, div_div_div_cancel_right₀ (by positivity)]
  field_simp

/-- The odds of tails on Lewis's account at the start of day `d`, from prior odds `k`: each day
they are multiplied by the fraction `(1 + (d+1) a) / (1 + d a + 2a)` of the noon alternatives
that survive midnight (`odds_alts_ssa`). -/
def lewisOdds (a : ℕ) (k : ℚ) : ℕ → ℚ
  | 0 => k
  | d + 1 => lewisOdds a k d * ((1 + (d + 1) * a) / (1 + d * a + 2 * a))

/-- The daily factor of `lewisOdds` is the one of `odds_alts_ssa`, with `m = 1 + (d+1) a` and
`M = 1 + d a + 2a`. -/
theorem lewisOdds_step {q : ℚ} (q0 : 0 < q) (q1 : q < 1) (a d : ℕ) :
    (ssa (strange q) (alts (1 + d * a + 2 * a))).world (alts (1 + (d + 1) * a)) true /
        (1 - (ssa (strange q) (alts (1 + d * a + 2 * a))).world (alts (1 + (d + 1) * a)) true) =
      q / (1 - q) * ((1 + (d + 1) * a) / (1 + d * a + 2 * a)) := by
  rw [odds_alts_ssa q0 q1 (by omega) (by nlinarith)]
  push_cast
  rfl

/-- **Up-and-Down on Lewis's account**: the daily factors telescope. After `d` days the odds of
tails are `k (1 + a) / (1 + (d + 1) a)`. -/
theorem upDown_lewis (a : ℕ) (k : ℚ) (d : ℕ) :
    lewisOdds a k d = k * (1 + a) / (1 + (d + 1) * a) := by
  induction d with
  | zero => simp only [lewisOdds, Nat.cast_zero, zero_add, one_mul]
            rw [mul_div_assoc, div_self (by positivity), mul_one]
  | succ d ih =>
    rw [lewisOdds, ih]
    have h1 : (1 : ℚ) + (d + 1) * a ≠ 0 := by positivity
    have h2 : (1 : ℚ) + d * a + 2 * a ≠ 0 := by positivity
    have h3 : (1 : ℚ) + ((d + 1 : ℕ) + 1) * a ≠ 0 := by positivity
    push_cast at h3 ⊢
    field_simp
    ring

/-- "Your credence that the coin came up heads will converge to 1": the odds of tails tend to
zero. -/
theorem upDown_lewis_tendsto {a : ℕ} (ha : 0 < a) (k : ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, lewisOdds a k d < ε := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  obtain ⟨D, hD⟩ := exists_nat_gt (k * (1 + a) / (ε * a))
  refine ⟨D, fun d hd => ?_⟩
  have hdq : (D : ℚ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by positivity)] at hD
  rw [upDown_lewis, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε haq]

end Alternatives

/-! ## The black and white rooms -/

section Rooms

/-- The colour of the room (`false` is black): on tails Monday is black and Tuesday white; on
heads a second fair coin `t` decides. -/
def roomCol : Coin → Bool → Bool → Bool := fun c t s =>
  match c with
  | .H => t
  | .T => s

private theorem card_room (c : Coin) (t col : Bool) :
    ((awake c).filter fun s => roomCol c t s = col).card =
      match c with
      | .H => if t = col then 1 else 0
      | .T => 1 := by
  revert c t col; decide

/-- The rooms are a tagging of the awakenings at rate `1/2`. -/
theorem room_tagging : Tagging (fun _ : Bool => (1 / 2 : ℚ)) awake roomCol (1 / 2) where
  pos _ := by norm_num
  sum_eq_one := by rw [Fintype.sum_bool]; norm_num
  rate_pos := by norm_num
  inj c t := by
    cases c
    · simp [awake]
    · intro a _ b _ h; exact h
  rate c col := by
    rw [Fintype.sum_bool]
    simp only [card_room, card_awake]
    cases c <;> cases col <;> norm_num

variable {θ : ℚ}

/-- **Compartmentalized conditionalization in the rooms**: with eyes closed the credence in
heads is `θ`; after seeing either colour it is `θ / (2 - θ)`: "your credence in heads/tails
will become 1/3 / 2/3". -/
theorem room_comp (c : Bool) :
    ∑ t, (ht (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world (untagged awake) (.H, t) = θ ∧
      ∑ t, (ht (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world
        (tagged awake roomCol c) (.H, t) = θ / (2 - θ) := by
  refine ⟨?_, ?_⟩
  · rw [ht_untagged room_tagging.sum_eq_one, ht_awake]
  · rw [ht_tagged room_tagging, elga_awake]

/-- **Elga's account in the rooms**: `θ / (2 - θ)` before and after. -/
theorem room_elga (c : Bool) :
    ∑ t, (elga (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world (untagged awake) (.H, t) =
        θ / (2 - θ) ∧
      ∑ t, (elga (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ))).world
        (tagged awake roomCol c) (.H, t) = θ / (2 - θ) := by
  refine ⟨?_, ?_⟩
  · rw [elga_untagged room_tagging.sum_eq_one, elga_awake]
  · rw [world_tagged_of_sync (elga_sync _) room_tagging, elga_awake]

/-- **Lewis's account in the rooms**: with the awakenings as reference class the credence in
heads is `θ` before and after the room is seen. -/
theorem room_lewis (h0 : 0 < θ) (h1 : θ < 1) (c : Bool) :
    ∑ t, (ssa (tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ)) (untagged awake)).world
      (tagged awake roomCol c) (.H, t) = θ := by
  have hle : (tagged awake roomCol c : Evidence (Coin × Bool) Bool) ≤ untagged awake :=
    fun x => Finset.filter_subset _ _
  simp only [ssa_world _ hle, Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool]
  simp only [tagged, untagged, tagPrior, coin, card_room, card_awake]
  have : (2 : ℚ) - 2 * θ + 2 * θ ≠ 0 := by norm_num
  cases c <;> norm_num <;> field_simp <;> ring

end Rooms

end SOA.Papers.Meacham

/-!
## Bostrom (2007): the hybrid model

N. Bostrom, *Sleeping Beauty and self-location: a hybrid model*, Synthese 157 (2007) 59–78,
doi:10.1007/s11229-006-9010-7 (`source/dese/bostrom2007.pdf`, the author's preprint).

### The model

Bostrom divides "one's credence in being any one particular duplicate with the total number of
duplicates", the duplicates being the agent-parts "in the same subjective evidential state as
her current agent-part". With the agent-parts of an evidential state as information set this is
the rule `DeSe.ht`: self-sampling whose reference class is the present information set
(`DeSe.ht_eq_ssa_self`). Its two constraints:

* **Constraint P**: on waking `P(H1) = 1/2`, `P(T1) = P(T2) = 1/4`, so
  `P(HEADS | H1 ∨ T1) = 2/3` (`constraint_P`, for a coin of chance `θ`).
* **Constraint P+ (corrected)**: `P+(HEADS | H1M ∨ T1M) = 1/2`, where `h1m`, `t1m` are the
  agent-parts that know that it is Monday (`constraint_Pplus`). These are other stages than
  `h1`, `t1`; on waking `P(H1M ∨ T1M) = 0` and the conditional credence is undefined
  (`mass_told_eq_zero`).

### Main results

* `mass_centres_eq_zero`: in the temporal model the information sets of two different histories
  are disjoint, so a rule supported on its information set gives the later information set
  credence zero. Conditionalization from one remembered history to the next is never
  applicable as it stands (Bostrom's point about `α⁻` and `α⁺`; Halpern §4.4: "these spaces are
  either disjoint or identical"). Elga and Lewis conditionalize by identifying the told stages
  with the waking ones (`ElgaLewis.CommonGround.told`); the hybrid model declines to.
* `extreme_lewis`, `extreme_elga`, `extreme_hybrid`: Extreme Sleeping Beauty with `N`
  awakenings on tails: `N θ / (N θ + 1 - θ)` after "Monday" on Lewis's view, `θ / (θ + N (1 - θ))`
  on waking on Elga's, `θ` throughout on the hybrid model. `highRoller`: Beauty the High Roller.
* `twoFold_heads`, `twoFold_monday`, `twoFold_told`: the hybrid model on the 2-fold problem:
  `P(HEADS) = 5/12`, `P(HEADS | MONDAY) = 10/17`, and `1/2` once told.
* **The hybrid model as a stream theory.** `doubleHalfer_iff`: a bridge on Lewis's experiment
  (weights on stages, read by `credAll`) has credence `θ` in heads on Sunday, on waking and
  after "Monday" iff its heads and tails weights balance at each of the three histories.
  `hybridBridge` is such a bridge (`hybrid_values`), with Bostrom's waking credences
  (`hybrid_centred`). `halting_ge_tuesday`: every such bridge stops, at the heads-Monday
  awakening and before she is told, at least as much weight as it gives Tuesday's awakening; so
  a bridge that never stops early gives Tuesday no weight (`leafOnly_doubleHalfer`).
  `hybrid_told_prob`: on waking, `hybridBridge` expects "it is Monday" to follow with
  probability `1/2`; `told_prob_le_half`: no double-halfer bridge with Constraint P's weight
  on Tuesday does better. The bridge is this file's construction. Bostrom's model assigns no
  probability on waking to being told next (`P(H1M ∨ T1M) = 0` is a credence about the present
  agent-part), so the `1/2` is a cost of realising his three credences in the stream framework
  and not a claim of his.

### Fidelity

* **Constraint P.** Source: "`P(H1) = 1/2`, `P(T1) = P(T2) = 1/4` … `P(HEADS | H1 ∨ T1) = 2/3`".
  Proved for chance `θ`: `θ`, `(1-θ)/2`, `(1-θ)/2`, `2θ / (1 + θ)`.
* **Corrected Constraint P+.** Source: "at that point Beauty knows that her current agent-part
  is either `h1m` or `t1m`. The information she has just obtained is therefore not `(H1 ∨ T1)`,
  but rather `(H1M ∨ T1M)`" and "`P(H1M ∨ T1M) = 0`, this expression is undefined". Proved on
  `ElgaLewis.lewisExp θ`, whose stages `monWake`, `monTold`, `tueWake` are `h1/t1`, `h1m/t1m`,
  `t2`. What the model gives up is `DeSe.Rule.CC` for hypothetical stronger evidence
  (`DeSe.ht_not_CC`); between remembered histories that principle is vacuous for it.
* **Extreme Sleeping Beauty.** Source: `P+(HEADS) = 1,000,001/1,000,002` for "a million
  subsequent days", that is `N = 1,000,001` awakenings on tails; and `1/1,000,002` for the
  Doppelganger version on the 1/3 view. Both are the instances `extreme_lewis_million`,
  `extreme_elga_million`.
* **Beauty the High Roller.** Source (note 13): "With `P(H*) = 2^{-10}` …, `P(M | H*) = 1`, and
  `P(M | ¬H*) = 2/1,000,002`", giving the ghost "99.8%" and an expected value of about `$798`.
  The story has "this procedure will be repeated for a total of one million days" if she loses.
  Read as a million awakenings in all, `P(M | ¬H*) = 1/1,000,000` and Lewis's credence is
  `1000000/1001023 ≈ 0.99898` (`highRoller`); read as a million days after Monday (the wording
  of Extreme Sleeping Beauty), `1/1,000,001` and `1000001/1001024` (`highRoller_subsequent`).
  Neither is the note's `2/1,000,002 = 1/500,001`, which gives `500001/501024 ≈ 0.99796`
  (`highRoller_source`). A slip of a factor two in the note; all three values are `99.8%` or
  `99.9%` to three figures, the expected value is `≈ $798` or `≈ $897`, and the conclusion drawn,
  that the bet has positive expected value on the 1/2 view, holds in each case. (The paragraph
  before the story also has the outcomes the other way round: a million awakenings if all ten
  land heads. The note follows the story.)
* **2-fold.** Source: `P(HEADS) = 5/12`, `P(HEADS | MONDAY) = (5/12)/(17/24) = 10/17`, and
  `1/2` for the agent-parts that know it is Monday. Proved by evaluation.
* **Stream theory.** Not in the source, which has no weights on streams and no probability of
  a next observation. Non-vacuity of `doubleHalfer_iff`: `hybrid_values`.
  Negative test: `ElgaLewis.forwardAddress` does not balance at waking and is Elga's
  (`ElgaLewis.elga_forward`).
* Excluded: the Presumptuous Philosopher and cosmological applications; Three Thousand Weeks
  (one world, so every rule here is the uniform distribution over its agent-parts).

### References

* N. Bostrom, as above.
* N. Bostrom, *Anthropic Bias*, Routledge 2002 (`source/bostrom`; the Self-Sampling Assumption).
-/
open Finset

namespace SOA.Papers.Bostrom.Hybrid

open SOA.Problems SOA.Papers.DeSe

/-! ## The two constraints -/

section Constraints

variable {θ : ℚ}

/-- **Constraint P**, for a coin of chance `θ`: on waking `P(H1) = θ`,
`P(T1) = P(T2) = (1 - θ) / 2`, and `P(HEADS | H1 ∨ T1) = 2θ / (1 + θ)`. -/
theorem constraint_P (h0 : 0 < θ) :
    ht (coin θ) awake .H false = θ ∧ ht (coin θ) awake .T false = (1 - θ) / 2 ∧
      ht (coin θ) awake .T true = (1 - θ) / 2 ∧
      ht (coin θ) awake .H false / (ht (coin θ) awake .H false + ht (coin θ) awake .T false) =
        2 * θ / (1 + θ) := by
  have hV : htMass (coin θ) awake = 1 := by
    rw [htMass, worlds_awake, Coin.sum_eq]; simp only [coin]; ring
  have a : ht (coin θ) awake .H false = θ := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  have b : ht (coin θ) awake .T false = (1 - θ) / 2 := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  have c : ht (coin θ) awake .T true = (1 - θ) / 2 := by
    rw [ht_apply _ (by simp [awake]), hV, card_awake]; simp [coin]
  refine ⟨a, b, c, ?_⟩
  rw [a, b, div_eq_div_iff (by linarith) (by linarith)]
  ring

open ElgaLewis Halpern in
/-- **Constraint P+, corrected**: among the agent-parts that know it is Monday the credence in
heads is its chance. -/
theorem constraint_Pplus (θ : ℚ) : htCred (lewisExp θ) {.H} hTold = θ := (htCred_lewis θ).2.2

end Constraints

section Disjoint

variable {W S α : Type*} [DecidableEq S] [DecidableEq α] [Fintype W] (X : Experiment W S α)

open Halpern

omit [DecidableEq S] in
/-- **Different remembered histories have disjoint information sets**, so a rule supported on
its information set gives a later one credence zero: there is nothing to conditionalize on. -/
theorem mass_centres_eq_zero {P : Rule W S} (hP : ∀ K w s, s ∉ K w → P K w s = 0)
    {h h' : List α} (hne : h ≠ h') : P.mass (centres X h) (centres X h') = 0 := by
  unfold Rule.mass
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun s hs => hP _ w s fun hs' => ?_
  rw [centres, Finset.mem_filter] at hs hs'
  exact hne (hs'.2.symm.trans hs.2)

open ElgaLewis in
/-- "`P(H1M ∨ T1M) = 0`": on waking the hybrid model gives no credence to the agent-parts that
know it is Monday. -/
theorem mass_told_eq_zero (θ : ℚ) :
    (ht (lewisExp θ).prior).mass (centres (lewisExp θ) hWake) (centres (lewisExp θ) hTold) = 0 :=
  mass_centres_eq_zero _ (fun K w s hs => by rw [ht, comp, ite_eq_right hs]) (by decide)

end Disjoint

/-! ## Extreme Sleeping Beauty -/

section Extreme

open Meacham

variable {θ : ℚ}

/-- **Extreme Sleeping Beauty on Lewis's view**: `N` awakenings on tails, then "it is Monday":
the credence in heads is `N θ / (N θ + 1 - θ)`. (`strange (1 - θ)` puts the tails world at
`true`.) -/
theorem extreme_lewis (h0 : 0 < θ) (N : ℕ) (hN : 0 < N) :
    1 - (ssa (strange (1 - θ)) (alts N)).world (alts 1) true = N * θ / (N * θ + 1 - θ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hnθ : 0 ≤ n * θ := mul_nonneg hn h0.le
  have hd : (0 : ℚ) < 1 - θ + (1 - (1 - θ)) * (n + 1) := by nlinarith
  have hd' : ((n + 1 : ℕ) : ℚ) * θ + 1 - θ ≠ 0 := by push_cast; nlinarith
  rw [sadisticScientists, eq_div_iff hd', one_sub_div hd.ne', div_mul_eq_mul_div,
    div_eq_iff hd.ne']
  push_cast
  ring

/-- **Extreme Sleeping Beauty on Elga's view**: on waking the credence in heads is
`θ / (θ + N (1 - θ))`. -/
theorem extreme_elga (N : ℕ) (hN : 0 < N) (h0 : 0 < θ) (h1 : θ < 1) :
    1 - (elga (strange (1 - θ))).world (alts N) true = θ / (θ + N * (1 - θ)) := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hd : (0 : ℚ) < (1 - θ) * N + (1 - (1 - θ)) := by nlinarith
  have hd' : (0 : ℚ) < θ + N * (1 - θ) := by nlinarith
  rw [alts_elga, one_sub_div hd.ne', div_eq_div_iff hd.ne' hd'.ne']
  ring

/-- **Extreme Sleeping Beauty on the hybrid model**: the chance of tails, whatever `N`. -/
theorem extreme_hybrid (N : ℕ) (hN : 0 < N) :
    (ht (strange (1 - θ))).world (alts N) true = 1 - θ ∧
      (ht (strange (1 - θ))).world (alts 1) true = 1 - θ :=
  ⟨alts_ht _ hN, alts_ht _ one_pos⟩

/-- "`P+(HEADS) = 1,000,001/1,000,002`." -/
theorem extreme_lewis_million :
    1 - (ssa (strange (1 - 1 / 2 : ℚ)) (alts 1000001)).world (alts 1) true =
      1000001 / 1000002 := by
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- "`P(HEADS) = 1/1,000,002`." -/
theorem extreme_elga_million :
    1 - (elga (strange (1 - 1 / 2 : ℚ))).world (alts 1000001) true = 1 / 1000002 := by
  rw [extreme_elga _ (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- **Beauty the High Roller.** `H*` (ten heads) has chance `2⁻¹⁰`; if it fails there are a
million awakenings. On Lewis's view, told that it is the first awakening, the credence in `H*`
is `1000000/1001023`, and the bet (win `1000` on `H*`, lose `100000` otherwise) has positive
expectation. -/
theorem highRoller :
    1 - (ssa (strange (1 - 1 / 1024 : ℚ)) (alts 1000000)).world (alts 1) true =
        1000000 / 1001023 ∧
      (0 : ℚ) < 1000000 / 1001023 * 1000 + (1 - 1000000 / 1001023) * (-100000) := by
  refine ⟨?_, by norm_num⟩
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- The other reading of the story, a million awakenings after Monday's: `1000001/1001024`. -/
theorem highRoller_subsequent :
    1 - (ssa (strange (1 - 1 / 1024 : ℚ)) (alts 1000001)).world (alts 1) true =
      1000001 / 1001024 := by
  rw [extreme_lewis (by norm_num) _ (by norm_num)]; norm_num

/-- The figures of the source's note 13: with `P(M | ¬H*) = 2/1,000,002` the posterior is
`500001/501024 ≈ 0.998`. -/
theorem highRoller_source :
    (1 / 1024 : ℚ) / (1 / 1024 + 2 / 1000002 * (1 - 1 / 1024)) = 500001 / 501024 ∧
      (997 / 1000 : ℚ) < 500001 / 501024 ∧ (500001 / 501024 : ℚ) < 999 / 1000 := by
  norm_num

end Extreme

/-! ## The 2-fold problem -/

section TwoFold

/-- The 2-fold problem. A world is the pair of coins of week 1 and week 2 (`true` is heads); an
agent-part is a week (`false` is week 1) and a day (`false` is Monday). She is awake on Monday,
and on Tuesday when the coin of that week fell tails. -/
def twoFold : Evidence (Bool × Bool) (Bool × Bool) :=
  fun c => univ.filter fun s => s.2 = false ∨ (if s.1 then c.2 else c.1) = false

/-- The agent-parts that know it is Monday: one per week, in every world. -/
def twoFoldTold : Evidence (Bool × Bool) (Bool × Bool) :=
  fun _ => univ.filter fun s => s.2 = false

/-- The hybrid credence of a centred proposition `A` at the information set `K`. -/
def centred (K : Evidence (Bool × Bool) (Bool × Bool))
    (A : Bool × Bool → Bool × Bool → Bool) : ℚ :=
  ∑ c, ∑ s ∈ K c, if A c s then ht (fun _ => (1 / 4 : ℚ)) K c s else 0

/-- "My current awakening is in a trial where the coin fell heads." -/
def inHeads : Bool × Bool → Bool × Bool → Bool := fun c s => if s.1 then c.2 else c.1

/-- **`P(HEADS) = 5/12`.** -/
theorem twoFold_heads : centred twoFold inHeads = 5 / 12 := by decide +kernel

/-- **`P(HEADS | MONDAY) = (5/12) / (17/24) = 10/17`.** -/
theorem twoFold_monday :
    centred twoFold (fun _ s => !s.2) = 17 / 24 ∧
      centred twoFold (fun c s => inHeads c s && !s.2) / centred twoFold (fun _ s => !s.2) =
        10 / 17 := by
  have a : centred twoFold (fun _ s => !s.2) = 17 / 24 := by decide +kernel
  have b : centred twoFold (fun c s => inHeads c s && !s.2) = 5 / 12 := by decide +kernel
  exact ⟨a, by rw [a, b]; norm_num⟩

/-- **Told that it is Monday, `1/2`.** -/
theorem twoFold_told : centred twoFoldTold inHeads = 1 / 2 := by decide +kernel

end TwoFold

/-! ## The hybrid model as a stream theory -/

section Stream

open ElgaLewis

variable (θ : ℚ)

/-- The weight of a bridge, in world `c`, on the streams beginning with `h`; it does not depend
on the chance. -/
def inner (b : Bridge Coin Stage) (c : Coin) (h : List Obs) : ℚ :=
  ∑ s ∈ ElgaLewis.stages c,
    if h <+: stream (lewisExp 0) (lewisExp 0).memory c s then b.sel c s else 0

theorem rhoAll_eq (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    rhoAll (lewisExp θ) (lewisExp θ).memory b E h =
      ∑ c ∈ E, (lewisExp θ).prior c * inner b c h := rfl

/-- The six weights. -/
theorem inner_values (b : Bridge Coin Stage) :
    (inner b .H hSun = b.sel .H .sun + b.sel .H .monWake + b.sel .H .monTold ∧
      inner b .T hSun = b.sel .T .sun + b.sel .T .monWake + b.sel .T .monTold +
        b.sel .T .tueWake) ∧
    (inner b .H hWake = b.sel .H .monWake + b.sel .H .monTold ∧
      inner b .T hWake = b.sel .T .monWake + b.sel .T .monTold + b.sel .T .tueWake) ∧
    (inner b .H hTold = b.sel .H .monTold ∧ inner b .T hTold = b.sel .T .monTold) := by
  have hT : (ElgaLewis.stages .T) = {.sun, .monWake, .monTold, .tueWake} := rfl
  have hH : (ElgaLewis.stages .H) = {.sun, .monWake, .monTold} := rfl
  have s1 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .sun = hSun := fun _ => rfl
  have s2 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .monWake = hWake := fun _ => rfl
  have s3 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .monTold = hTold := fun _ => rfl
  have s4 : ∀ c, stream (lewisExp 0) (lewisExp 0).memory c .tueWake = hWake := fun _ => rfl
  have p1 : hSun <+: hSun := by decide
  have p2 : hSun <+: hWake := by decide
  have p3 : hSun <+: hTold := by decide
  have p4 : ¬ hWake <+: hSun := by decide
  have p5 : hWake <+: hWake := by decide
  have p6 : hWake <+: hTold := by decide
  have p7 : ¬ hTold <+: hSun := by decide
  have p8 : ¬ hTold <+: hWake := by decide
  have p9 : hTold <+: hTold := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_left p1, ite_eq_left p2, ite_eq_left p3]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_left p1, ite_eq_left p2,
      ite_eq_left p3, ite_eq_left p2]; ring
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_right p4, ite_eq_left p5, ite_eq_left p6]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_right p4, ite_eq_left p5,
      ite_eq_left p6, ite_eq_left p5]; ring
  · rw [inner, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide), s1, s2, s3,
      ite_eq_right p7, ite_eq_right p8, ite_eq_left p9]; ring
  · rw [inner, hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), s1, s2, s3, s4, ite_eq_right p7, ite_eq_right p8,
      ite_eq_left p9, ite_eq_right p8]; ring

variable {θ}

/-- The credence in heads of a bridge at a history, by its heads and tails weights. -/
theorem credAll_heads (b : Bridge Coin Stage) (h : List Obs) :
    credAll (lewisExp θ) (lewisExp θ).memory b {.H} h =
      θ * inner b .H h / (θ * inner b .H h + (1 - θ) * inner b .T h) := by
  rw [credAll, rhoAll_eq, rhoAll_eq, Finset.sum_singleton, Coin.sum_eq, prior_heads,
    prior_tails]

/-- A bridge has the chance of heads as its credence at `h` iff its heads and tails weights on
the streams through `h` are equal. -/
theorem credAll_heads_eq_iff (h0 : 0 < θ) (h1 : θ < 1) (b : Bridge Coin Stage) {h : List Obs}
    (hH : 0 < inner b .H h) (hT : 0 ≤ inner b .T h) :
    credAll (lewisExp θ) (lewisExp θ).memory b {.H} h = θ ↔ inner b .H h = inner b .T h := by
  have hd : 0 < θ * inner b .H h + (1 - θ) * inner b .T h := by
    have := mul_pos h0 hH
    have := mul_nonneg (sub_pos.2 h1).le hT
    linarith
  rw [credAll_heads, div_eq_iff hd.ne']
  constructor
  · intro e
    have : θ * (1 - θ) * (inner b .H h - inner b .T h) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos h0 (sub_pos.2 h1)).ne'
    · linarith
  · intro e; rw [e]; ring

/-- **The double halfers among the bridges.** A nonnegative bridge with weight on the heads
stream through "Monday" has credence `θ` in heads on Sunday, on waking and after "it is Monday"
iff its heads and tails weights balance at each of the three histories. -/
theorem doubleHalfer_iff (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold) :
    (credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
        credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
        credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) ↔
      b.sel .H .sun = b.sel .T .sun ∧
        b.sel .H .monWake = b.sel .T .monWake + b.sel .T .tueWake ∧
        b.sel .H .monTold = b.sel .T .monTold := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values b
  have n := hb
  have i1 : 0 < inner b .H hSun := by rw [a1]; linarith [n .H .sun, n .H .monWake]
  have i2 : 0 ≤ inner b .T hSun := by
    rw [a2]; linarith [n .T .sun, n .T .monWake, n .T .monTold, n .T .tueWake]
  have i3 : 0 < inner b .H hWake := by rw [b1]; linarith [n .H .monWake]
  have i4 : 0 ≤ inner b .T hWake := by
    rw [b2]; linarith [n .T .monWake, n .T .monTold, n .T .tueWake]
  have i5 : 0 < inner b .H hTold := by rw [c1]; exact hpos
  have i6 : 0 ≤ inner b .T hTold := by rw [c2]; exact n .T .monTold
  rw [credAll_heads_eq_iff h0 h1 b i1 i2, credAll_heads_eq_iff h0 h1 b i3 i4,
    credAll_heads_eq_iff h0 h1 b i5 i6, a1, a2, b1, b2, c1, c2]
  constructor
  · rintro ⟨e1, e2, e3⟩; exact ⟨by linarith, by linarith, e3⟩
  · rintro ⟨e1, e2, e3⟩; exact ⟨by linarith, by linarith, e3⟩

/-- **What a double-halfer bridge gives up.** It stops, at the heads-Monday awakening and before
"it is Monday", at least the weight it gives to Tuesday's awakening. -/
theorem halting_ge_tuesday (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) :
    b.sel .T .tueWake ≤ b.sel .H .monWake := by
  have := ((doubleHalfer_iff h0 h1 hb hpos).1 hd).2.1
  linarith [hb .T .monWake]

/-- **A double halfer that never stops early is sure that it is Monday.** For a leaf-only
bridge the three credences are `θ` only if Tuesday's awakening has weight zero: Arntzenius's
option of updating to "it is now Monday". -/
theorem leafOnly_doubleHalfer (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold) (hl : b.LeafOnly (lewisExp θ) (lewisExp θ).memory)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ) :
    b.sel .T .tueWake = 0 := by
  have hw : b.sel .H .monWake = 0 :=
    hl .H .monWake (show Stage.monWake ∈ ElgaLewis.stages .H by decide)
      (by rw [threads_memory]; decide)
  have := halting_ge_tuesday h0 h1 hb hpos hd
  exact le_antisymm (by linarith) (hb .T .tueWake)

/-- **The hybrid bridge.** Two programs. One follows Beauty from Sunday through Monday's
awakening until she is told that it is Monday. The other outputs the awakening at which she
has not been told the day: Tuesday's on tails, and on heads Monday's, where it stops. -/
def hybridBridge : Bridge Coin Stage :=
  ⟨fun c s =>
    match c, s with
    | .H, .monWake => 1
    | .H, .monTold => 1
    | .T, .monTold => 1
    | .T, .tueWake => 1
    | _, _ => 0⟩

theorem hybridBridge_nonneg : hybridBridge.Nonneg := by
  intro c s; cases c <;> cases s <;> simp [hybridBridge]

/-- **The hybrid model is a stream theory**: `hybridBridge` has credence `θ` in heads on
Sunday, on waking and after "it is Monday". -/
theorem hybrid_values (h0 : 0 < θ) (h1 : θ < 1) :
    credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hTold = θ :=
  (doubleHalfer_iff h0 h1 hybridBridge_nonneg (by simp [hybridBridge])).2
    ⟨rfl, by simp [hybridBridge], rfl⟩

/-- **Constraint P for the hybrid bridge**: of the weight through an awakening, the share of
the heads world is `θ` and the share of Tuesday's awakening is `(1 - θ) / 2`. -/
theorem hybrid_centred :
    rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge {.H} hWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = θ ∧
      (lewisExp θ).prior .T * hybridBridge.sel .T .tueWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = (1 - θ) / 2 := by
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := inner_values hybridBridge
  have e1 : inner hybridBridge .H hWake = 2 := by rw [b1]; simp [hybridBridge]; norm_num
  have e2 : inner hybridBridge .T hWake = 2 := by rw [b2]; simp [hybridBridge]; norm_num
  rw [rhoAll_eq, rhoAll_eq, Finset.sum_singleton, Coin.sum_eq, e1, e2, prior_heads,
    prior_tails, show θ * 2 + (1 - θ) * 2 = 2 by ring]
  constructor
  · ring
  · simp [hybridBridge]

/-- **The price.** On waking, the hybrid bridge gives probability `1/2` to being told next that
it is Monday: half of the weight at an awakening ends there. A sure-to-continue bridge gives
`1 - (1 - θ) tT / (θ hM + (1 - θ)(tM + tT))`, and `1` only by ignoring Tuesday. -/
theorem hybrid_told_prob :
    rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hTold /
      rhoAll (lewisExp θ) (lewisExp θ).memory hybridBridge univ hWake = 1 / 2 := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values hybridBridge
  have e1 : inner hybridBridge .H hWake = 2 := by rw [b1]; simp [hybridBridge]; norm_num
  have e2 : inner hybridBridge .T hWake = 2 := by rw [b2]; simp [hybridBridge]; norm_num
  have e3 : inner hybridBridge .H hTold = 1 := by rw [c1]; simp [hybridBridge]
  have e4 : inner hybridBridge .T hTold = 1 := by rw [c2]; simp [hybridBridge]
  rw [rhoAll_eq, rhoAll_eq, Coin.sum_eq, Coin.sum_eq, e1, e2, e3, e4, prior_heads, prior_tails,
    show θ * 2 + (1 - θ) * 2 = 2 by ring, show θ * 1 + (1 - θ) * 1 = 1 by ring]

/-- **`1/2` is the most any such bridge can give.** A double-halfer bridge that gives Tuesday's
awakening the share `(1 - θ) / 2` of Constraint P expects "it is Monday" to follow an awakening
with probability at most `1/2`. So the price paid by `hybridBridge` does not come from the
choice of that bridge. -/
theorem told_prob_le_half (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ)
    (hP : (lewisExp θ).prior .T * b.sel .T .tueWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake = (1 - θ) / 2) :
    rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold /
      rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake ≤ 1 / 2 := by
  obtain ⟨-, e2, e3⟩ := (doubleHalfer_iff h0 h1 hb hpos).1 hd
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values b
  have hW : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake =
      b.sel .H .monWake + b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, b1, b2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e2 - (1 - θ) * e3
  have hT : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold = b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, c1, c2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e3
  have hWpos : 0 < b.sel .H .monWake + b.sel .H .monTold := by linarith [hb .H .monWake]
  rw [hW, prior_tails, div_eq_iff hWpos.ne'] at hP
  have h1' : 0 < 1 - θ := by linarith
  have hTue : b.sel .T .tueWake = (b.sel .H .monWake + b.sel .H .monTold) / 2 := by
    have : (1 - θ) * (b.sel .T .tueWake - (b.sel .H .monWake + b.sel .H .monTold) / 2) = 0 := by
      linear_combination hP
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1'.ne'
    · linarith
  have hle : b.sel .T .tueWake ≤ b.sel .H .monWake := by rw [e2]; linarith [hb .T .monWake]
  rw [hT, hW, div_le_iff₀ hWpos]
  linarith

/-- The hybrid bridge is certain on Sunday of waking (unlike `ElgaLewis.forwardAddress`). -/
theorem hybrid_certain_wake :
    CertainFor (lewisExp θ) (lewisExp θ).memory hybridBridge hSun .wake := by
  have key : ∀ c s, hybridBridge.sel c s ≠ 0 →
      hWake <+: stream (lewisExp 0) (lewisExp 0).memory c s := by decide +kernel
  exact fun c s _ hne _ => key c s hne

end Stream

end SOA.Papers.Bostrom.Hybrid

