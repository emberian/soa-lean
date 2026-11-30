import SOA

/-!
# Forgetful Sleeping Beauty after the experiment (Armstrong, SOA post §2.3)

Sleeping Beauty is woken on Monday; on tails she is given an amnesia drug and woken again on
Tuesday. There are three awakening streams, `(H, Mon)`, `(T, Mon)`, `(T, Tue)`, and every
awakening has the same distribution of experiences (she is never told the day or the coin).
On Wednesday she wakes once more and remembers one awakening.

SOA's semimeasure is a weighted sum over observation streams. What happens to the
`(T, Mon)` stream on Wednesday is a modelling choice, and the post records both:

* **stream death** (§2.3): the `(T, Mon)` stream has no continuation. Wednesday histories
  extend only the `(H, Mon)` and `(T, Tue)` streams;
* **merger** (footnote 5r2d68xam4e): the two tails streams merge, so the `(T, Mon)` stream
  continues into the same Wednesday as the `(T, Tue)` stream.

## Main results

* `post_awake`: during the experiment, under either reading, `P(H | e) = w_HMon / (sum of the
  three weights)`.
* `post_wednesday_death`: on Wednesday with stream death, `P(H) = w_HMon / (w_HMon + w_TTue)`.
* `post_wednesday_merger`: on Wednesday with merger, `P(H) = w_HMon / (sum of the three)`.
* `post_death_censusWeights` (`= 2/3`, the post's "two-thirder" value), `post_merger_censusWeights`
  (`= 1/2`), `post_awake_censusWeights` (`= 1/2`): Stuart's weights `(1/2, 1/4, 1/4)`, i.e. the
      coin prior
  times the census bridge of `SOA.census`.
* `post_death_slotWeights` (`= 1/2`), `post_merger_slotWeights` (`= 1/3`): the same two readings
  under the slot bridge's weights `(1/4, 1/4, 1/4)`.
* `sum_rho_death_wednesday`, `sum_rho_merger_wednesday`: under stream death the Wednesday extensions
  of an awakening history carry `w_TMon · K e` less mass than the history itself (the
  semimeasure loses the dead stream); under merger no mass is lost.

The weights `w` are arbitrary rationals in the general theorems; the life kernels `Kw`
(awakening experience) and `Kd` (Wednesday experience) are arbitrary functions on a finite
type of observations.
-/

namespace SOA.Forgetful

/-- The three awakenings of forgetful Sleeping Beauty. -/
inductive Awakening
  /-- Heads, Monday. -/
  | hMon
  /-- Tails, Monday. -/
  | tMon
  /-- Tails, Tuesday. -/
  | tTue
  deriving DecidableEq

instance : Fintype Awakening :=
  ⟨{.hMon, .tMon, .tTue}, fun a => by cases a <;> simp⟩

/-- The coin outcome of each awakening. -/
def Awakening.coin : Awakening → Coin
  | .hMon => .H
  | .tMon => .T
  | .tTue => .T

/-- The two readings of Wednesday for the `(T, Mon)` stream. -/
inductive Reading
  /-- The `(T, Mon)` stream ends after Monday (§2.3). -/
  | death
  /-- The `(T, Mon)` stream merges with the `(T, Tue)` stream into one Wednesday. -/
  | merger
  deriving DecidableEq

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The observation stream of awakening `a` whose awakening experience is `e` and whose
Wednesday experience is `f`. Under stream death the `(T, Mon)` stream stops at `[e]`. -/
def stream : Reading → Awakening → α → α → List α
  | .death, .tMon, e, _ => [e]
  | _, _, e, f => [e, f]

/-- SOA's stream semimeasure restricted to awakenings in `S`: the weight of streams that begin
with `h`. Each awakening `a` has weight `w a`; its awakening experience has law `Kw` and its
Wednesday experience law `Kd`. -/
def rhoOn (S : Awakening → Prop) [DecidablePred S] (r : Reading) (w : Awakening → ℚ)
    (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  ∑ a, ∑ e, ∑ f, if S a ∧ h <+: stream r a e f then w a * Kw e * Kd f else 0

/-- `ρ(h)`: total weight of streams beginning with `h`. -/
def rho (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  rhoOn (fun _ => True) r w Kw Kd h

/-- `P(H | h) = ρ(h, coin = H) / ρ(h)`. -/
def post (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (h : List α) : ℚ :=
  rhoOn (fun a => a.coin = .H) r w Kw Kd h / rho r w Kw Kd h

theorem Awakening.univ_eq : (Finset.univ : Finset Awakening) = {.hMon, .tMon, .tTue} := rfl

theorem Awakening.sum_eq {M : Type} [AddCommMonoid M] (g : Awakening → M) :
    ∑ a, g a = g .hMon + g .tMon + g .tTue := by
  rw [Awakening.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-! ### Single-stream contributions -/

theorem sum_wednesday (r : Reading) (a : Awakening) (w : Awakening → ℚ) (Kw Kd : α → ℚ)
    (e f : α) :
    (∑ e', ∑ f', if [e, f] <+: stream r a e' f' then w a * Kw e' * Kd f' else 0) =
      if r = .death ∧ a = .tMon then 0 else w a * Kw e * Kd f := by
  cases r <;> cases a <;>
    simp [stream, List.cons_prefix_cons, eq_comm (a := e), eq_comm (a := f), ite_and]

theorem sum_awake (r : Reading) (a : Awakening) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α) :
    (∑ e', ∑ f', if [e] <+: stream r a e' f' then w a * Kw e' * Kd f' else 0) =
      w a * Kw e * ∑ f, Kd f := by
  cases r <;> cases a <;>
    simp [stream, List.cons_prefix_cons, eq_comm (a := e), Finset.mul_sum]

theorem rhoOn_wednesday (S : Awakening → Prop) [DecidablePred S] (r : Reading)
    (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α) :
    rhoOn S r w Kw Kd [e, f] =
      (∑ a, if S a ∧ ¬ (r = .death ∧ a = .tMon) then w a else 0) * (Kw e * Kd f) := by
  rw [rhoOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, true_and]
    rw [sum_wednesday]
    split_ifs <;> ring
  · simp [hS]

theorem rhoOn_awake (S : Awakening → Prop) [DecidablePred S] (r : Reading) (w : Awakening → ℚ)
    (Kw Kd : α → ℚ) (e : α) :
    rhoOn S r w Kw Kd [e] = (∑ a, if S a then w a else 0) * (Kw e * ∑ f, Kd f) := by
  rw [rhoOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, true_and, ite_true]
    rw [sum_awake]
    ring
  · simp [hS]

/-! ### The posteriors -/

theorem post_wednesday_death (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α)
    (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death w Kw Kd [e, f] = w .hMon / (w .hMon + w .tTue) := by
  simp only [post, rho, rhoOn_wednesday, Awakening.sum_eq]
  simp only [Awakening.coin, reduceCtorEq, and_false, not_false_eq_true, and_self, ite_true,
    ite_false, and_true, not_true_eq_false, add_zero]
  exact mul_div_mul_right _ _ (mul_ne_zero he hf)

theorem post_wednesday_merger (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e f : α)
    (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger w Kw Kd [e, f] = w .hMon / (w .hMon + w .tMon + w .tTue) := by
  simp only [post, rho, rhoOn_wednesday, Awakening.sum_eq]
  simp only [Awakening.coin, reduceCtorEq, not_false_eq_true, and_self, ite_true,
    ite_false, false_and, add_zero]
  exact mul_div_mul_right _ _ (mul_ne_zero he hf)

/-- During the experiment both readings agree: the awakening history `[e]` does not yet see
whether the `(T, Mon)` stream continues. -/
theorem post_awake (r : Reading) (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (he : Kw e ≠ 0) (hKd : ∑ f, Kd f = 1) :
    post r w Kw Kd [e] = w .hMon / (w .hMon + w .tMon + w .tTue) := by
  simp only [post, rho, rhoOn_awake, Awakening.sum_eq, hKd, mul_one]
  simp only [Awakening.coin, reduceCtorEq, ite_true, ite_false, add_zero]
  exact mul_div_mul_right _ _ he

/-! ### Mass bookkeeping: death loses the `(T, Mon)` stream, merger loses nothing -/

theorem sum_rho_death_wednesday (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (hKd : ∑ f, Kd f = 1) :
    ∑ f, rho .death w Kw Kd [e, f] = rho .death w Kw Kd [e] - w .tMon * Kw e := by
  simp only [rho, rhoOn_wednesday, rhoOn_awake, Awakening.sum_eq, hKd, ← Finset.mul_sum]
  simp only [reduceCtorEq, and_false, not_false_eq_true, and_self, ite_true, ite_false,
    not_true_eq_false, add_zero, mul_one]
  ring

theorem sum_rho_merger_wednesday (w : Awakening → ℚ) (Kw Kd : α → ℚ) (e : α)
    (hKd : ∑ f, Kd f = 1) :
    ∑ f, rho .merger w Kw Kd [e, f] = rho .merger w Kw Kd [e] := by
  simp only [rho, rhoOn_wednesday, rhoOn_awake, Awakening.sum_eq, hKd, ← Finset.mul_sum]
  simp only [reduceCtorEq, false_and, not_false_eq_true, and_self, ite_true, mul_one]

/-! ### Stuart's numbers -/

/-- SOA's in-experiment weights from the post: `1/2` on `(H, Mon)`, `1/4` on each tails
awakening. They are the coin prior `1/2` times the census bridge `SOA.census` (weight `1` for
the only heads awakening, `1/2` for each tails awakening). -/
def censusWeights : Awakening → ℚ
  | .hMon => 1 / 2 * SOA.census.sel ⟨.H, .A⟩ .A
  | .tMon => 1 / 2 * SOA.census.sel ⟨.T, .A⟩ .A
  | .tTue => 1 / 2 * SOA.census.sel ⟨.T, .A⟩ .B

/-- The slot bridge `SOA.slot` (name a day, halt if she is asleep then) gives `1/4` to each
awakening. -/
def slotWeights : Awakening → ℚ
  | .hMon => 1 / 2 * SOA.slot.sel ⟨.H, .A⟩ .A
  | .tMon => 1 / 2 * SOA.slot.sel ⟨.T, .A⟩ .A
  | .tTue => 1 / 2 * SOA.slot.sel ⟨.T, .A⟩ .B

theorem censusWeights_eq : censusWeights = fun a => match a with
    | .hMon => (1 / 2 : ℚ) | .tMon => 1 / 4 | .tTue => 1 / 4 := by
  funext a; cases a <;> norm_num [censusWeights, SOA.census]

/-- **The post's "two-thirder".** -/
theorem post_death_censusWeights (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death censusWeights Kw Kd [e, f] = 2 / 3 := by
  rw [post_wednesday_death _ _ _ _ _ he hf]
  norm_num [censusWeights, SOA.census]

/-- **The merger reading of footnote 5r2d68xam4e: back to `1/2`.** -/
theorem post_merger_censusWeights (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger censusWeights Kw Kd [e, f] = 1 / 2 := by
  rw [post_wednesday_merger _ _ _ _ _ he hf]
  norm_num [censusWeights, SOA.census]

/-- In the experiment SOA is a halfer, under either reading. -/
theorem post_awake_censusWeights (r : Reading) (Kw Kd : α → ℚ) (e : α) (he : Kw e ≠ 0)
    (hKd : ∑ f, Kd f = 1) :
    post r censusWeights Kw Kd [e] = 1 / 2 := by
  rw [post_awake _ _ _ _ _ he hKd]
  norm_num [censusWeights, SOA.census]

theorem post_death_slotWeights (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .death slotWeights Kw Kd [e, f] = 1 / 2 := by
  rw [post_wednesday_death _ _ _ _ _ he hf]
  norm_num [slotWeights, SOA.slot]

theorem post_merger_slotWeights (Kw Kd : α → ℚ) (e f : α) (he : Kw e ≠ 0) (hf : Kd f ≠ 0) :
    post .merger slotWeights Kw Kd [e, f] = 1 / 3 := by
  rw [post_wednesday_merger _ _ _ _ _ he hf]
  norm_num [slotWeights, SOA.slot]

/-! ### Instances: the hypotheses are met by real experience laws -/

/-- Two possible awakening experiences, two possible Wednesday experiences, fair. -/
example : post .death censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2)
    [true, false] = 2 / 3 :=
  post_death_censusWeights _ _ _ _ (by norm_num) (by norm_num)

example : post .merger censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2)
    [true, false] = 1 / 2 :=
  post_merger_censusWeights _ _ _ _ (by norm_num) (by norm_num)

/-- The two readings really differ, and the dead stream really loses mass. -/
example : post .death censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2) [true, false]
    ≠ post .merger censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2) [true, false] := by
  rw [post_death_censusWeights _ _ _ _ (by norm_num) (by norm_num),
    post_merger_censusWeights _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

example : ∑ f, rho .death censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2) [true, f]
    < rho .death censusWeights (fun _ : Bool => (1 / 2 : ℚ)) (fun _ => 1 / 2) [true] := by
  rw [sum_rho_death_wednesday _ _ _ _ (by norm_num)]
  simp [censusWeights, SOA.census]


/-! ### Deprecated names -/

@[deprecated post_death_censusWeights (since := "2026-11-30")]
alias census_wednesday_death := post_death_censusWeights
@[deprecated post_merger_censusWeights (since := "2026-11-30")]
alias census_wednesday_merger := post_merger_censusWeights
@[deprecated post_awake_censusWeights (since := "2026-11-30")]
alias census_awake := post_awake_censusWeights
@[deprecated post_death_slotWeights (since := "2026-11-30")]
alias slot_wednesday_death := post_death_slotWeights
@[deprecated post_merger_slotWeights (since := "2026-11-30")]
alias slot_wednesday_merger := post_merger_slotWeights
@[deprecated sum_rho_death_wednesday (since := "2026-11-30")]
alias wednesday_mass_death := sum_rho_death_wednesday
@[deprecated sum_rho_merger_wednesday (since := "2026-11-30")]
alias wednesday_mass_merger := sum_rho_merger_wednesday

end SOA.Forgetful
