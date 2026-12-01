import SOA.Solomonoff.Semicomputable

/-!
# Levin's theorem: every lower semicomputable semimeasure is `M T`

`SOA.Solomonoff.Semicomputable` shows that `M T` is a lower semicomputable semimeasure for every
monotone machine `T`. This file proves the converse: every lower semicomputable semimeasure `ν`
on finite bit strings is `M T` for some monotone machine `T`, on all nonempty strings. This is
the second sentence of Theorem 2.4 in Müller, *Law without law* (Quantum 4, 301 (2020)), which he
quotes from Li–Vitányi; it is usually attributed to Levin (Zvonkin–Levin 1970), which was not
consulted for this proof.

Normalisation conventions. `ν : List Bool → ℝ≥0∞` is a semimeasure if `ν [] ≤ 1` and
`ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x`. Every machine has `M T [] = 1`, so equality at the
empty string holds exactly when `ν [] = 1`; this is Müller's "for all non-empty strings".
Lower semicomputable is `LowerSemicomputable`: a computable family of fractions
`(q x n).1 / (q x n).2`, increasing in `n`, with supremum `ν x`.

## The construction

The machine is given by a table `Levin.lev q t` for each input length `t`, pairing every input
word of length `t` with the output word it *owns*; `M T z` is the limit of the share of input
words whose output extends `z`. Passing from level `t` to `t + 1`:

* every word hands its output to both of its one-bit extensions (`Levin.inherit`), so nothing
  is ever retracted and the run function is monotone;
* one string `x = Levin.req t` is topped up (`Levin.promote`): input words owned by exactly the
  parent of `x` are given `x` instead, until `x` holds `⌊(q x t).1 / (q x t).2 * 2 ^ (t + 1)⌋`
  words or the parent has none left.

A string never holds more than its mass (`Levin.cnt_mul_le`). It reaches its mass because every
string is requested at arbitrarily late stages and, by induction along the string, its parent
holds at least the mass of both children, so the parent cannot run out forever
(`Levin.le_M_levinMachine_append`).

The table is computed by iterating a computable step (`Levin.computable_lev`), in which only the
approximation `q` is not primitive recursive.

## Main results

* `levinMachine`: the machine.
* `exists_monoMachine_M_eq_of_ne_nil`: Levin's theorem.
* `exists_monoMachine_M_eq`: the form with `ν [] = 1`, where `M T = ν` everywhere.
* `exists_monoMachine_M_eq_iff`: the semimeasures of monotone machines are exactly the lower
  semicomputable semimeasures with value `1` at the empty string.
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff

namespace Levin

/-- A table entry: an input word and the output word it currently owns. -/
abbrev Entry := List Bool × List Bool

/-! ### Extending the input words by one bit -/

/-- Each input word passes its output to both of its one-bit extensions. -/
def inherit (L : List Entry) : List Entry :=
  L.flatMap fun e => [(e.1 ++ [false], e.2), (e.1 ++ [true], e.2)]

theorem mem_inherit {L : List Entry} {e : Entry} :
    e ∈ inherit L ↔ ∃ e' ∈ L, ∃ b, e = (e'.1 ++ [b], e'.2) := by
  simp only [inherit, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Bool.exists_bool]

theorem countP_inherit (φ : List Bool → Bool) (L : List Entry) :
    (inherit L).countP (fun e => φ e.2) = 2 * L.countP fun e => φ e.2 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' : (L.flatMap fun e => [(e.1 ++ [false], e.2), (e.1 ++ [true], e.2)]).countP
        (fun e => φ e.2) = 2 * L.countP fun e => φ e.2 := ih
    simp only [inherit, List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil,
      ih']
    cases φ a.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem length_inherit (L : List Entry) : (inherit L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' : (L.flatMap fun e => [(e.1 ++ [false], e.2), (e.1 ++ [true], e.2)]).length =
        2 * L.length := ih
    simp only [inherit, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      ih']
    omega

theorem nodup_map_fst_inherit {L : List Entry} (h : (L.map Prod.fst).Nodup) :
    ((inherit L).map Prod.fst).Nodup := by
  rw [inherit, List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun e _ => by simp, ?_⟩
  refine (List.pairwise_map.1 h).imp fun {a b} hab => ?_
  intro w hw hw'
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
  rcases hw with rfl | rfl <;> rcases hw' with h | h <;>
    exact hab (List.append_singleton_inj.1 h).1

/-! ### Promoting input words from an output to a longer one -/

/-- Give the first `k` input words that own exactly `y` the output `x` instead. -/
def promote (k : ℕ) (y x : List Bool) : List Entry → List Entry
  | [] => []
  | e :: L =>
    if e.2 = y ∧ 0 < k then (e.1, x) :: promote (k - 1) y x L else e :: promote k y x L

theorem promote_cons_pos {k : ℕ} {y x : List Bool} {e : Entry} (L : List Entry)
    (h : e.2 = y ∧ 0 < k) : promote k y x (e :: L) = (e.1, x) :: promote (k - 1) y x L := by
  rw [promote, ite_eq_left h]

theorem promote_cons_neg {k : ℕ} {y x : List Bool} {e : Entry} (L : List Entry)
    (h : ¬(e.2 = y ∧ 0 < k)) : promote k y x (e :: L) = e :: promote k y x L := by
  rw [promote, ite_eq_right h]

theorem map_fst_promote (k : ℕ) (y x : List Bool) (L : List Entry) :
    (promote k y x L).map Prod.fst = L.map Prod.fst := by
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.2 = y ∧ 0 < k
    · rw [promote_cons_pos L h, List.map_cons, List.map_cons, ih]
    · rw [promote_cons_neg L h, List.map_cons, List.map_cons, ih]

theorem length_promote (k : ℕ) (y x : List Bool) (L : List Entry) :
    (promote k y x L).length = L.length := by
  simpa using congrArg List.length (map_fst_promote k y x L)

theorem mem_promote {k : ℕ} {y x : List Bool} {L : List Entry} {e : Entry}
    (he : e ∈ promote k y x L) : e ∈ L ∨ ((e.1, y) ∈ L ∧ e.2 = x) := by
  induction L generalizing k with
  | nil => simp [promote] at he
  | cons a L ih =>
    by_cases h : a.2 = y ∧ 0 < k
    · rw [promote_cons_pos L h, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inr ⟨by rw [← h.1]; exact List.mem_cons_self, rfl⟩
      · rcases ih he with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩
    · rw [promote_cons_neg L h, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl List.mem_cons_self
      · rcases ih he with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩

theorem promote_self (k : ℕ) (y : List Bool) (L : List Entry) : promote k y y L = L := by
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.2 = y ∧ 0 < k
    · rw [promote_cons_pos L h, ih, ← h.1]
    · rw [promote_cons_neg L h, ih]

/-- Promotion does not change the count of a property that `y` and `x` share. -/
theorem countP_promote_of_eq (φ : List Bool → Bool) {y x : List Bool} (h : φ x = φ y) (k : ℕ)
    (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) = L.countP fun e => φ e.2 := by
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    by_cases hk : e.2 = y ∧ 0 < k
    · rw [promote_cons_pos L hk, List.countP_cons, List.countP_cons, ih, h, hk.1]
    · rw [promote_cons_neg L hk, List.countP_cons, List.countP_cons, ih]

/-- Promotion moves `min k (number of owners of y)` words to a property that `x` has and `y`
lacks. -/
theorem countP_promote_gain (φ : List Bool → Bool) {y x : List Bool} (hx : φ x = true)
    (hy : φ y = false) (k : ℕ) (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) =
      L.countP (fun e => φ e.2) + min k (L.countP fun e => decide (e.2 = y)) := by
  induction L generalizing k with
  | nil => simp [promote]
  | cons e L ih =>
    by_cases hk : e.2 = y ∧ 0 < k
    · have hk0 := hk.2
      rw [promote_cons_pos L hk, List.countP_cons, List.countP_cons, List.countP_cons, ih,
        hk.1, hx, hy]
      simp only [decide_true, ite_true, Bool.false_eq_true, ite_false]
      omega
    · rw [promote_cons_neg L hk, List.countP_cons, List.countP_cons, List.countP_cons, ih]
      by_cases he : e.2 = y
      · have hk0 : k = 0 := by
          by_contra h0
          exact hk ⟨he, Nat.pos_of_ne_zero h0⟩
        simp [he, hy, hk0]
      · simp only [he, decide_false, Bool.false_eq_true, ite_false]
        omega

/-- Promotion removes `min k (number of owners of y)` words from a property that `y` has and
`x` lacks. -/
theorem countP_promote_loss (φ : List Bool → Bool) {y x : List Bool} (hx : φ x = false)
    (hy : φ y = true) (k : ℕ) (L : List Entry) :
    (promote k y x L).countP (fun e => φ e.2) + min k (L.countP fun e => decide (e.2 = y)) =
      L.countP fun e => φ e.2 := by
  induction L generalizing k with
  | nil => simp [promote]
  | cons e L ih =>
    by_cases hk : e.2 = y ∧ 0 < k
    · have hk0 := hk.2
      have := ih (k - 1)
      rw [promote_cons_pos L hk, List.countP_cons, List.countP_cons, List.countP_cons,
        hk.1, hx, hy]
      simp only [decide_true, ite_true, Bool.false_eq_true, ite_false]
      omega
    · have := ih k
      rw [promote_cons_neg L hk, List.countP_cons, List.countP_cons, List.countP_cons]
      by_cases he : e.2 = y
      · have hk0 : k = 0 := by
          by_contra h0
          exact hk ⟨he, Nat.pos_of_ne_zero h0⟩
        subst hk0
        simp only [Nat.zero_min, add_zero] at this ⊢
        rw [this]
      · simp only [he, decide_false, Bool.false_eq_true, ite_false]
        omega

theorem prefix_cases (y o : List Bool) :
    (if y <+: o then 1 else 0 : ℕ) = (if o = y then 1 else 0) +
      (if y ++ [false] <+: o then 1 else 0) + (if y ++ [true] <+: o then 1 else 0) := by
  have f1 : ∀ b, y ++ [b] <+: o → y <+: o ∧ o ≠ y := fun b h =>
    ⟨(List.prefix_append _ _).trans h, fun he => by simpa [he] using h.length_le⟩
  have f2 : y ++ [false] <+: o → y ++ [true] <+: o → False := fun h h' => by
    have := (List.prefix_of_prefix_length_le h h' (by simp)).eq_of_length (by simp)
    simpa using List.append_cancel_left this
  have f3 : y <+: o → o = y ∨ y ++ [false] <+: o ∨ y ++ [true] <+: o := by
    rintro ⟨s, rfl⟩
    rcases s with _ | ⟨b, s⟩
    · exact Or.inl (List.append_nil y)
    · have hb : y ++ [b] <+: y ++ b :: s := ⟨s, by simp⟩
      cases b
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hb)
  have f4 : o = y → y <+: o := fun h => h ▸ List.prefix_rfl
  have f1f := f1 false
  have f1t := f1 true
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The owners of exactly `y`, of an extension of `y ++ [false]` and of an extension of
`y ++ [true]` partition the owners of an extension of `y`. -/
theorem countP_prefix_eq (y : List Bool) (L : List Entry) :
    L.countP (fun e => decide (y <+: e.2)) =
      L.countP (fun e => decide (e.2 = y)) + L.countP (fun e => decide (y ++ [false] <+: e.2)) +
        L.countP (fun e => decide (y ++ [true] <+: e.2)) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have := prefix_cases y e.2
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    omega

/-- The output owned by the input word `p` in the table `L` (`[]` if `p` is not a key). -/
def lookup (L : List Entry) (p : List Bool) : List Bool :=
  (L.map Prod.snd).getI (@List.idxOf _ instBEqOfDecidableEq p (L.map Prod.fst))

/-- Looking a word up in a table with distinct keys. -/
theorem lookup_eq {L : List Entry} (h : (L.map Prod.fst).Nodup) {p o : List Bool}
    (hp : (p, o) ∈ L) : lookup L p = o := by
  induction L with
  | nil => simp at hp
  | cons e L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp [lookup]
    · have hne : e.1 ≠ p := fun he => h.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hp')
      have hb : (@BEq.beq _ instBEqOfDecidableEq e.1 p) = false := by simpa using hne
      have := ih h.2 hp'
      simp only [lookup, List.map_cons, List.idxOf_cons, hb] at this ⊢
      exact this

theorem primrec_lookup : Primrec₂ lookup :=
  Primrec.list_getI.comp
    (Primrec.list_map Primrec.fst (Primrec.snd.comp Primrec.snd).to₂)
    (Primrec.list_idxOf.comp Primrec.snd
      (Primrec.list_map Primrec.fst (Primrec.fst.comp Primrec.snd).to₂))

/-! ### The table of owners, level by level -/

/-- The string whose mass is topped up at stage `t`. Every string is requested at arbitrarily
late stages (`exists_req_eq`). -/
def req (t : ℕ) : List Bool := (Encodable.decode (α := List Bool) t.unpair.1).getD []

theorem exists_req_eq (x : List Bool) (N : ℕ) : ∃ t, N ≤ t ∧ req t = x :=
  ⟨Nat.pair (Encodable.encode x) N, Nat.right_le_pair _ _, by simp [req]⟩

variable (q : List Bool → ℕ → ℕ × ℕ)

/-- The number of the `N` input words that `x` is entitled to at stage `t`:
`⌊(q x t).1 / (q x t).2 * N⌋`. -/
def target (t : ℕ) (x : List Bool) (N : ℕ) : ℕ := (q x t).1 * N / (q x t).2

/-- One stage: extend every input word by a bit, then promote words owned by the parent of the
requested string `req t` to `req t`, as many as it is entitled to and the parent can spare. -/
def step (t : ℕ) (L : List Entry) : List Entry :=
  promote (target q t (req t) (inherit L).length -
      (inherit L).countP fun e => decide (req t <+: e.2))
    (req t).dropLast (req t) (inherit L)

/-- The table at level `t`: every input word of length `t` with the output it owns. -/
def lev : ℕ → List Entry
  | 0 => [([], [])]
  | t + 1 => step q t (lev t)

/-- The run function of Levin's machine: look the input word up in the table of its level. -/
def run (p : List Bool) : List Bool := lookup (lev q p.length) p

theorem map_fst_step (t : ℕ) (L : List Entry) :
    (step q t L).map Prod.fst = (inherit L).map Prod.fst :=
  map_fst_promote _ _ _ _

theorem nodup_map_fst_lev (t : ℕ) : ((lev q t).map Prod.fst).Nodup := by
  induction t with
  | zero => simp [lev]
  | succ t ih =>
    rw [lev, map_fst_step]
    exact nodup_map_fst_inherit ih

theorem mem_map_fst_lev {t : ℕ} {w : List Bool} : w ∈ (lev q t).map Prod.fst ↔ w.length = t := by
  induction t generalizing w with
  | zero => simp [lev]
  | succ t ih =>
    rw [lev, map_fst_step, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', he', b, rfl⟩ := mem_inherit.1 he
      have := ih.1 (List.mem_map_of_mem (f := Prod.fst) he')
      simp [this]
    · intro hw
      have hne : w ≠ [] := by
        rintro rfl
        simp at hw
      obtain ⟨e', he', he⟩ := List.mem_map.1 (ih.2 (show w.dropLast.length = t by simp [hw]))
      exact ⟨(e'.1 ++ [w.getLast hne], e'.2), mem_inherit.2 ⟨e', he', _, rfl⟩, by
        rw [he, List.dropLast_append_getLast]⟩

theorem length_lev (t : ℕ) : (lev q t).length = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [lev, step, length_promote, length_inherit, ih, pow_succ, mul_comm]

theorem run_eq {p o : List Bool} (h : (p, o) ∈ lev q p.length) : run q p = o :=
  lookup_eq (nodup_map_fst_lev q _) h

theorem mem_lev_run (p : List Bool) : (p, run q p) ∈ lev q p.length := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((mem_map_fst_lev q).2 (rfl : p.length = p.length))
  rwa [run_eq q (o := e.2) he]

theorem length_of_mem_lev {t : ℕ} {e : Entry} (h : e ∈ lev q t) : e.1.length = t :=
  (mem_map_fst_lev q).1 (List.mem_map_of_mem (f := Prod.fst) h)

/-- Every entry of the next level extends an entry of this level, in input and in output. -/
theorem exists_of_mem_lev_succ {t : ℕ} {e : Entry} (h : e ∈ lev q (t + 1)) :
    ∃ p b o, (p, o) ∈ lev q t ∧ e.1 = p ++ [b] ∧ o <+: e.2 := by
  rw [lev, step] at h
  rcases mem_promote h with h | ⟨h, hx⟩
  · obtain ⟨e', he', b, rfl⟩ := mem_inherit.1 h
    exact ⟨e'.1, b, e'.2, he', rfl, List.prefix_rfl⟩
  · obtain ⟨e', he', b, he⟩ := mem_inherit.1 h
    rw [Prod.mk.injEq] at he
    exact ⟨e'.1, b, e'.2, he', he.1, by rw [← he.2, hx]; exact List.dropLast_prefix _⟩

theorem run_prefix_run_append_singleton (p : List Bool) (b : Bool) :
    run q p <+: run q (p ++ [b]) := by
  have h := mem_lev_run q (p ++ [b])
  rw [List.length_append, List.length_singleton] at h
  obtain ⟨p', b', o, ho, hp, hpre⟩ := exists_of_mem_lev_succ q h
  have hp' : p ++ [b] = p' ++ [b'] := hp
  have hpre' : o <+: run q (p ++ [b]) := hpre
  obtain ⟨rfl, -⟩ := List.append_singleton_inj.1 hp'
  rwa [← run_eq q ho] at hpre'

theorem run_mono (p r : List Bool) (h : p <+: r) : run q p <+: run q r := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton s b ih =>
    rw [← List.append_assoc]
    exact ih.trans (run_prefix_run_append_singleton q _ b)

/-! ### Computability of the run function -/

theorem primrec_inherit : Primrec inherit :=
  Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const false)) (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.const true)) (Primrec.snd.comp Primrec.snd))
        (Primrec.const []))).to₂

theorem promote_eq_foldl (k : ℕ) (y x : List Bool) (L : List Entry) (acc : List Entry) :
    (L.foldl (fun (s : ℕ × List Entry) (e : Entry) =>
      if e.2 = y ∧ 0 < s.1 then (s.1 - 1, s.2 ++ [(e.1, x)]) else (s.1, s.2 ++ [e]))
      (k, acc)).2 = acc ++ promote k y x L := by
  induction L generalizing k acc with
  | nil => simp [promote]
  | cons e L ih =>
    by_cases h : e.2 = y ∧ 0 < k
    · rw [List.foldl_cons, promote_cons_pos L h, ite_eq_left h, ih, List.append_assoc,
        List.singleton_append]
    · rw [List.foldl_cons, promote_cons_neg L h, ite_eq_right h, ih, List.append_assoc,
        List.singleton_append]

theorem primrec_promote :
    Primrec fun a : ℕ × List Bool × List Bool × List Entry =>
      promote a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hh : Primrec₂ fun (a : ℕ × List Bool × List Bool × List Entry)
      (se : (ℕ × List Entry) × Entry) =>
      if se.2.2 = a.2.1 ∧ 0 < se.1.1 then (se.1.1 - 1, se.1.2 ++ [(se.2.1, a.2.2.1)])
      else (se.1.1, se.1.2 ++ [se.2]) := by
    have s1 : Primrec fun z : (ℕ × List Bool × List Bool × List Entry) ×
        ((ℕ × List Entry) × Entry) => z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have s2 : Primrec fun z : (ℕ × List Bool × List Bool × List Entry) ×
        ((ℕ × List Entry) × Entry) => z.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have e0 : Primrec fun z : (ℕ × List Bool × List Bool × List Entry) ×
        ((ℕ × List Entry) × Entry) => z.2.2 := Primrec.snd.comp Primrec.snd
    have ay : Primrec fun z : (ℕ × List Bool × List Bool × List Entry) ×
        ((ℕ × List Entry) × Entry) => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have ax : Primrec fun z : (ℕ × List Bool × List Bool × List Entry) ×
        ((ℕ × List Entry) × Entry) => z.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.ite
      ((Primrec.eq.comp (Primrec.snd.comp e0) ay).and (Primrec.nat_lt.comp (Primrec.const 0) s1))
      (Primrec.pair (Primrec.nat_sub.comp s1 (Primrec.const 1))
        (Primrec.list_concat.comp s2 (Primrec.pair (Primrec.fst.comp e0) ax)))
      (Primrec.pair s1 (Primrec.list_concat.comp s2 e0))
  have := Primrec.snd.comp (Primrec.list_foldl
    (f := fun a : ℕ × List Bool × List Bool × List Entry => a.2.2.2)
    (g := fun a => (a.1, ([] : List Entry)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.pair Primrec.fst (Primrec.const [])) hh)
  exact this.of_eq fun a => by
    rw [promote_eq_foldl, List.nil_append]

theorem primrec_req : Primrec req :=
  Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.const [])

theorem primrec_dropLast : Primrec (List.dropLast : List Bool → List Bool) :=
  (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    Primrec.id).of_eq fun _ => (List.dropLast_eq_take).symm

theorem primrec_decide_prefix :
    Primrec₂ fun (h l : List Bool) => decide (h <+: l) :=
  (Primrec.eq.decide.comp₂ Primrec₂.left
    (Primrec.list_take.comp₂ (Primrec.list_length.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
    fun _ _ => decide_eq_decide.2 List.prefix_iff_eq_take.symm

variable {q}

theorem computable_step (hq : Computable₂ q) :
    Computable fun a : ℕ × List Entry => step q a.1 a.2 := by
  have hx : Computable fun a : ℕ × List Entry => req a.1 := primrec_req.to_comp.comp Computable.fst
  have hL : Computable fun a : ℕ × List Entry => inherit a.2 :=
    primrec_inherit.to_comp.comp Computable.snd
  have hqa : Computable fun a : ℕ × List Entry => q (req a.1) a.1 := hq.comp hx Computable.fst
  have htarget : Computable fun a : ℕ × List Entry => target q a.1 (req a.1) (inherit a.2).length :=
    Primrec.nat_div.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hqa) (Computable.list_length.comp hL))
      (Computable.snd.comp hqa)
  have hcount : Computable fun a : ℕ × List Entry =>
      (inherit a.2).countP fun e => decide (req a.1 <+: e.2) :=
    Computable.list_countP hL
      (primrec_decide_prefix.to_comp.comp (hx.comp Computable.fst)
        (Computable.snd.comp Computable.snd)).to₂
  exact primrec_promote.to_comp.comp
    (Computable.pair (Primrec.nat_sub.to_comp.comp htarget hcount)
      (Computable.pair (primrec_dropLast.to_comp.comp hx) (Computable.pair hx hL)))

theorem computable_lev (hq : Computable₂ q) : Computable (lev q) := by
  refine (Computable.nat_rec Computable.id (Computable.const [(([] : List Bool), ([] : List Bool))])
    ((computable_step hq).comp Computable.snd).to₂).of_eq fun t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [id_eq] at ih ⊢; rw [ih]; rfl

theorem computable_run (hq : Computable₂ q) : Computable (run q) :=
  primrec_lookup.to_comp.comp ((computable_lev hq).comp Computable.list_length) Computable.id

/-! ### Counting owners -/

variable (q)

/-- The number of input words of length `t` whose output extends `z`. -/
def cnt (t : ℕ) (z : List Bool) : ℕ := (lev q t).countP fun e => decide (z <+: e.2)

/-- The number of input words of length `t` whose output is exactly `y`: the words that `y` can
still pass on to its children. -/
def free (t : ℕ) (y : List Bool) : ℕ := (lev q t).countP fun e => decide (e.2 = y)

theorem cnt_zero {z : List Bool} (hz : z ≠ []) : cnt q 0 z = 0 := by
  simp [cnt, lev, hz]

theorem cnt_eq_free_add (t : ℕ) (y : List Bool) :
    cnt q t y = free q t y + cnt q t (y ++ [false]) + cnt q t (y ++ [true]) :=
  countP_prefix_eq y _

theorem prefix_dropLast_iff {z x : List Bool} (h : z ≠ x) : z <+: x ↔ z <+: x.dropLast := by
  rcases List.eq_nil_or_concat' x with rfl | ⟨y, a, rfl⟩
  · rfl
  · rw [List.dropLast_concat, List.prefix_concat_iff]
    exact or_iff_right h

theorem cnt_succ_of_ne {t : ℕ} {z : List Bool} (h : z ≠ req t) :
    cnt q (t + 1) z = 2 * cnt q t z := by
  rw [cnt, lev, step, countP_promote_of_eq (fun o => decide (z <+: o))
    (decide_eq_decide.2 (prefix_dropLast_iff h)), countP_inherit (fun o => decide (z <+: o))]
  rfl

theorem dropLast_ne {x : List Bool} (hx : x ≠ []) : x ≠ x.dropLast := fun h => by
  have := congrArg List.length h
  rw [List.length_dropLast] at this
  have := List.length_pos_iff.2 hx
  omega

theorem cnt_succ_req {t : ℕ} (hx : req t ≠ []) :
    cnt q (t + 1) (req t) = 2 * cnt q t (req t) +
      min (target q t (req t) (2 ^ (t + 1)) - 2 * cnt q t (req t))
        (2 * free q t (req t).dropLast) := by
  have hy : decide (req t <+: (req t).dropLast) = false :=
    decide_eq_false fun h => dropLast_ne hx
      ((List.dropLast_prefix _).eq_of_length_le h.length_le).symm
  rw [cnt, lev, step, countP_promote_gain (fun o => decide (req t <+: o))
    (decide_eq_true List.prefix_rfl) hy, length_inherit, length_lev,
    countP_inherit (fun o => decide (req t <+: o)),
    countP_inherit (fun o => decide (o = (req t).dropLast)), ← pow_succ']
  rfl

theorem free_succ_req {t : ℕ} (hx : req t ≠ []) :
    free q (t + 1) (req t).dropLast +
      min (target q t (req t) (2 ^ (t + 1)) - 2 * cnt q t (req t))
        (2 * free q t (req t).dropLast) = 2 * free q t (req t).dropLast := by
  have h : free q (t + 1) (req t).dropLast +
      min (target q t (req t) (inherit (lev q t)).length -
          (inherit (lev q t)).countP fun e => decide (req t <+: e.2))
        ((inherit (lev q t)).countP fun e => decide (e.2 = (req t).dropLast)) =
      (inherit (lev q t)).countP fun e => decide (e.2 = (req t).dropLast) :=
    countP_promote_loss (fun o => decide (o = (req t).dropLast))
      (decide_eq_false (dropLast_ne hx)) (decide_eq_true rfl) _ _
  rw [length_inherit, length_lev, countP_inherit (fun o => decide (req t <+: o)),
    countP_inherit (fun o => decide (o = (req t).dropLast)), ← pow_succ'] at h
  exact h

/-- The requested string never exceeds its entitlement by being topped up. -/
theorem cnt_succ_req_le {t : ℕ} (hx : req t ≠ []) :
    cnt q (t + 1) (req t) ≤ max (2 * cnt q t (req t)) (target q t (req t) (2 ^ (t + 1))) := by
  have := cnt_succ_req q hx
  omega

/-- After a top-up, either the requested string has its full entitlement, or its parent has
nothing left to give: all of the parent's words belong to its two children. -/
theorem target_le_or_cnt_eq {t : ℕ} (hx : req t ≠ []) :
    target q t (req t) (2 ^ (t + 1)) ≤ cnt q (t + 1) (req t) ∨
      cnt q (t + 1) (req t).dropLast = cnt q (t + 1) ((req t).dropLast ++ [false]) +
        cnt q (t + 1) ((req t).dropLast ++ [true]) := by
  have h₁ := cnt_succ_req q hx
  have h₂ := free_succ_req q hx
  have h₃ := cnt_eq_free_add q (t + 1) (req t).dropLast
  omega

end Levin

open Levin in
/-- **Levin's machine** for a computable family `q` of rational lower approximations
`(q x t).1 / (q x t).2`: at stage `t` it distributes the `2 ^ t` input words of length `t` among
the output strings so that the share of each string follows its approximation. -/
def levinMachine {q : List Bool → ℕ → ℕ × ℕ} (hq : Computable₂ q) : MonoMachine Bool where
  run := run q
  mono := run_mono q
  comp := computable_run hq

namespace Levin

variable {q : List Bool → ℕ → ℕ × ℕ} (hq : Computable₂ q)

theorem prefixCount_levinMachine (z : List Bool) (t : ℕ) :
    prefixCount (levinMachine hq) z t = cnt q t z := by
  have hperm : (bitWords t).Perm ((lev q t).map Prod.fst) :=
    (List.perm_ext_iff_of_nodup (nodup_bitWords t) (nodup_map_fst_lev q t)).2 fun w => by
      rw [mem_bitWords, mem_map_fst_lev]
  unfold prefixCount
  rw [hperm.countP_eq, List.countP_map, cnt]
  refine List.countP_congr fun e he => ?_
  have hrun : run q e.1 = e.2 :=
    run_eq q (show (e.1, e.2) ∈ lev q e.1.length by rwa [length_of_mem_lev q he])
  simp only [Function.comp_apply, decide_eq_true_eq, levinMachine, hrun]

/-- The mass of `z` in Levin's machine is the limit of its shares of the input words. -/
theorem M_levinMachine (z : List Bool) :
    M (levinMachine hq) z = ⨆ t, (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t := by
  simp only [M_eq_iSup_prefixCount, prefixCount_levinMachine]

theorem cnt_mul_le_M (z : List Bool) (t : ℕ) :
    (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t ≤ M (levinMachine hq) z := by
  rw [M_levinMachine]
  exact le_iSup (fun t => (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t) t

include hq in
theorem monotone_cnt_mul (z : List Bool) : Monotone fun t => (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t := by
  simpa only [prefixCount_levinMachine] using monotone_prefixCount_mul (levinMachine hq) z

/-! ### Rounding the approximations -/

/-- `⌊a/d · 2ⁿ⌋ / 2ⁿ ≤ a/d < (⌊a/d · 2ⁿ⌋ + 1) / 2ⁿ`, in `ℝ≥0∞`, for a finite fraction. -/
theorem floor_bounds (a d n : ℕ) (h : (a : ℝ≥0∞) / d ≠ ⊤) :
    ((a * 2 ^ n / d : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n ≤ (a : ℝ≥0∞) / d ∧
      (a : ℝ≥0∞) / d < (((a * 2 ^ n / d : ℕ) : ℝ≥0∞) + 1) * 2⁻¹ ^ n := by
  have h2 : (2 : ℝ≥0∞) ^ n ≠ 0 := by positivity
  have h2' : (2 : ℝ≥0∞) ^ n ≠ ⊤ := by finiteness
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ha : a = 0 := by
      by_contra ha
      exact h (by simp [ENNReal.div_zero, ha])
    subst ha
    simpa using ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
  · have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
    have hdt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt), ← ENNReal.mul_div_right_comm,
        ENNReal.div_le_iff_le_mul (Or.inl h2) (Or.inl h2')]
      exact_mod_cast Nat.div_mul_le_self (a * 2 ^ n) d
    · rw [ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdt), ← ENNReal.mul_div_right_comm,
        ENNReal.lt_div_iff_mul_lt (Or.inl h2) (Or.inl h2')]
      have : a * 2 ^ n < (a * 2 ^ n / d + 1) * d :=
        (Nat.lt_mul_div_succ (a * 2 ^ n) hd).trans_eq (Nat.mul_comm _ _)
      exact_mod_cast this

/-! ### The limit of the shares -/

section Limit

variable {ν : List Bool → ℝ≥0∞}
  (hsup : ∀ x, ν x = ⨆ n, ((q x n).1 : ℝ≥0∞) / (q x n).2)
  (hmono : ∀ x, Monotone fun n => ((q x n).1 : ℝ≥0∞) / (q x n).2)
  (hfin : ∀ x, ν x ≠ ⊤)

include hsup in
theorem approx_le (x : List Bool) (n : ℕ) : ((q x n).1 : ℝ≥0∞) / (q x n).2 ≤ ν x := by
  rw [hsup x]
  exact le_iSup (fun n => ((q x n).1 : ℝ≥0∞) / (q x n).2) n

include hsup hfin in
theorem approx_ne_top (x : List Bool) (n : ℕ) : ((q x n).1 : ℝ≥0∞) / (q x n).2 ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin x) (approx_le hsup x n)

theorem two_mul_cast_mul (c t : ℕ) :
    ((2 * c : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) = (c : ℝ≥0∞) * 2⁻¹ ^ t := by
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc,
    mul_comm (2⁻¹ ^ t : ℝ≥0∞), ← mul_assoc (2 : ℝ≥0∞),
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

include hsup hfin in
/-- No nonempty string ever holds more than its mass. -/
theorem cnt_mul_le {z : List Bool} (hz : z ≠ []) (t : ℕ) :
    (cnt q t z : ℝ≥0∞) * 2⁻¹ ^ t ≤ ν z := by
  induction t with
  | zero => simp [cnt_zero q hz]
  | succ t ih =>
    by_cases h : z = req t
    · subst h
      have htar : (target q t (req t) (2 ^ (t + 1)) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) ≤
          ((q (req t) t).1 : ℝ≥0∞) / (q (req t) t).2 :=
        (floor_bounds _ _ (t + 1) (approx_ne_top hsup hfin _ _)).1
      rcases le_max_iff.1 (cnt_succ_req_le q hz) with h1 | h1
      · calc (cnt q (t + 1) (req t) : ℝ≥0∞) * 2⁻¹ ^ (t + 1)
            ≤ ((2 * cnt q t (req t) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) :=
              mul_le_mul_left (Nat.cast_le.2 h1) _
          _ = (cnt q t (req t) : ℝ≥0∞) * 2⁻¹ ^ t := two_mul_cast_mul _ _
          _ ≤ ν (req t) := ih
      · exact (mul_le_mul_left (Nat.cast_le.2 h1) _).trans (htar.trans (approx_le hsup _ _))
    · rw [cnt_succ_of_ne q h, two_mul_cast_mul]
      exact ih

include hsup hfin in
theorem M_levinMachine_le {z : List Bool} (hz : z ≠ []) : M (levinMachine hq) z ≤ ν z := by
  rw [M_levinMachine]
  exact iSup_le (cnt_mul_le hsup hfin hz)

include hsup hmono hfin in
/-- The inductive step of Levin's theorem: if the parent `y` holds at least the mass of its two
children, then the child `y ++ [b]` reaches its full mass. Otherwise its approximations
eventually exceed its share by a fixed margin, so at every late request the parent must have
run out of words; but then the parent's mass is at most the child's share plus the sibling's
mass, which is too little. -/
theorem le_M_levinMachine_append (y : List Bool) (b : Bool)
    (hpar : ν (y ++ [b]) + ν (y ++ [!b]) ≤ M (levinMachine hq) y) :
    ν (y ++ [b]) ≤ M (levinMachine hq) (y ++ [b]) := by
  by_contra hlt
  rw [not_le] at hlt
  have hlt' := hlt
  rw [hsup (y ++ [b])] at hlt'
  obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.1 hlt'
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_two_pow_lt (tsub_pos_of_lt hn₀).ne'
  have hj' : M (levinMachine hq) (y ++ [b]) + 2⁻¹ ^ j <
      ((q (y ++ [b]) n₀).1 : ℝ≥0∞) / (q (y ++ [b]) n₀).2 := lt_tsub_iff_left.1 hj
  have hsib : y ++ [!b] ≠ [] := by simp
  have key : ∀ s, (cnt q s y : ℝ≥0∞) * 2⁻¹ ^ s ≤
      M (levinMachine hq) (y ++ [b]) + ν (y ++ [!b]) := by
    intro s
    obtain ⟨t, ht, hreq⟩ := exists_req_eq (y ++ [b]) (max s (max n₀ j))
    have hst : s ≤ t + 1 := by omega
    have hnt : n₀ ≤ t := by omega
    have hjt : j ≤ t + 1 := by omega
    have hx : req t ≠ [] := by simp [hreq]
    have hor := target_le_or_cnt_eq q hx
    rw [hreq, List.dropLast_concat] at hor
    rcases hor with hA | hB
    · exfalso
      have h1 : ((q (y ++ [b]) t).1 : ℝ≥0∞) / (q (y ++ [b]) t).2 <
          ((target q t (y ++ [b]) (2 ^ (t + 1)) : ℝ≥0∞) + 1) * 2⁻¹ ^ (t + 1) :=
        (floor_bounds _ _ (t + 1) (approx_ne_top hsup hfin _ _)).2
      have h2 : ((target q t (y ++ [b]) (2 ^ (t + 1)) : ℝ≥0∞) + 1) * 2⁻¹ ^ (t + 1) ≤
          M (levinMachine hq) (y ++ [b]) + 2⁻¹ ^ j := by
        rw [add_mul, one_mul]
        exact add_le_add
          ((mul_le_mul_left (Nat.cast_le.2 hA) _).trans (cnt_mul_le_M hq _ _))
          (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) hjt)
      exact lt_irrefl _ (((h1.trans_le h2).trans hj').trans_le (hmono (y ++ [b]) hnt))
    · have hmass : (cnt q (t + 1) y : ℝ≥0∞) * 2⁻¹ ^ (t + 1) =
          (cnt q (t + 1) (y ++ [b]) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) +
            (cnt q (t + 1) (y ++ [!b]) : ℝ≥0∞) * 2⁻¹ ^ (t + 1) := by
        rw [hB, Nat.cast_add, add_mul]
        cases b
        · rfl
        · exact add_comm _ _
      calc (cnt q s y : ℝ≥0∞) * 2⁻¹ ^ s
          ≤ (cnt q (t + 1) y : ℝ≥0∞) * 2⁻¹ ^ (t + 1) := monotone_cnt_mul hq y hst
        _ = _ := hmass
        _ ≤ M (levinMachine hq) (y ++ [b]) + ν (y ++ [!b]) :=
          add_le_add (cnt_mul_le_M hq _ _) (cnt_mul_le hsup hfin hsib _)
  have hy : M (levinMachine hq) y ≤ M (levinMachine hq) (y ++ [b]) + ν (y ++ [!b]) := by
    rw [M_levinMachine hq y]
    exact iSup_le key
  exact lt_irrefl _ ((hpar.trans hy).trans_lt (ENNReal.add_lt_add_right (hfin _) hlt))

end Limit

end Levin

/-! ### Levin's theorem -/

/-- A semimeasure on bit strings is bounded by its value at the empty string. -/
theorem le_nil_of_superadditive {ν : List Bool → ℝ≥0∞}
    (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) (x : List Bool) : ν x ≤ ν [] := by
  induction x using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton x b ih =>
    refine le_trans ?_ ((hsemi x).trans ih)
    cases b
    · exact le_self_add
    · exact le_add_self

/-- **Levin's theorem** (the converse half of Müller's Theorem 2.4). Every lower semicomputable
semimeasure `ν` on bit strings is the semimeasure of a monotone machine, on all nonempty
strings. At the empty string `M T [] = 1` for every machine, while `ν []` may be smaller. -/
theorem exists_monoMachine_M_eq_of_ne_nil {ν : List Bool → ℝ≥0∞} (hν : LowerSemicomputable ν)
    (hnil : ν [] ≤ 1) (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) :
    ∃ T : MonoMachine Bool, ∀ x, x ≠ [] → M T x = ν x := by
  obtain ⟨q, hq, hmono, hsup⟩ := hν
  have hfin : ∀ x, ν x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_nil_of_superadditive hsemi x).trans hnil)
  have main : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ M (levinMachine hq) x ∧
      (x ≠ [] → M (levinMachine hq) x = ν x) := by
    intro x
    induction x using List.reverseRecOn with
    | nil => exact ⟨by rw [M_nil]; exact (hsemi []).trans hnil, fun h => absurd rfl h⟩
    | append_singleton y b ih =>
      have hpar : ν (y ++ [b]) + ν (y ++ [!b]) ≤ M (levinMachine hq) y := by
        cases b
        · exact ih.1
        · rw [add_comm]
          exact ih.1
      have heq : M (levinMachine hq) (y ++ [b]) = ν (y ++ [b]) :=
        le_antisymm (Levin.M_levinMachine_le hq hsup hfin (by simp))
          (Levin.le_M_levinMachine_append hq hsup hmono hfin y b hpar)
      exact ⟨heq ▸ hsemi _, fun _ => heq⟩
  exact ⟨levinMachine hq, fun x => (main x).2⟩

/-- **Levin's theorem**, normalised form: a lower semicomputable semimeasure with `ν [] = 1` is
exactly `M T` for a monotone machine `T`. -/
theorem exists_monoMachine_M_eq {ν : List Bool → ℝ≥0∞} (hν : LowerSemicomputable ν)
    (hnil : ν [] = 1) (hsemi : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) :
    ∃ T : MonoMachine Bool, M T = ν := by
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_of_ne_nil hν hnil.le hsemi
  refine ⟨T, funext fun x => ?_⟩
  rcases eq_or_ne x [] with rfl | hx
  · rw [M_nil, hnil]
  · exact hT x hx

/-- **The semimeasures of monotone machines are exactly the lower semicomputable semimeasures**
with value `1` at the empty string (Zvonkin–Levin). -/
theorem exists_monoMachine_M_eq_iff {ν : List Bool → ℝ≥0∞} :
    (∃ T : MonoMachine Bool, M T = ν) ↔
      LowerSemicomputable ν ∧ ν [] = 1 ∧ ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨lowerSemicomputable_M T, M_nil T, fun x => ?_⟩
    have h := sum_M_append_singleton_le T x {false, true}
    rwa [Finset.sum_pair (by decide)] at h
  · rintro ⟨h₁, h₂, h₃⟩
    exact exists_monoMachine_M_eq h₁ h₂ h₃

/-! ### An instance: a semimeasure that loses mass -/

/-- `ν x = 4^{-|x|}` is a lower semicomputable semimeasure that loses half of its mass at every
step. It is not presented by a machine, and Levin's theorem provides one. -/
example : ∃ T : MonoMachine Bool, ∀ x, M T x = 2⁻¹ ^ (2 * x.length) := by
  have hq : Computable₂ fun (x : List Bool) (_ : ℕ) => (1, (bitWords (2 * x.length)).length) :=
    (Computable.pair (Computable.const 1)
      (Computable.list_length.comp (primrec_bitWords.to_comp.comp
        ((Primrec.nat_double.comp Primrec.list_length).to_comp.comp Computable.fst)))).to₂
  have hval : ∀ x : List Bool, (((1 : ℕ) : ℝ≥0∞)) / ((bitWords (2 * x.length)).length : ℕ) =
      2⁻¹ ^ (2 * x.length) := fun x => by
    rw [length_bitWords, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, one_div, ENNReal.inv_pow]
  have hν : LowerSemicomputable fun x : List Bool => (2⁻¹ : ℝ≥0∞) ^ (2 * x.length) :=
    ⟨_, hq, fun _ => monotone_const, fun x => by rw [iSup_const, hval]⟩
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq hν (by simp) fun x => by
    have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 ≤ 2⁻¹ :=
      pow_le_of_le_one (zero_le) (ENNReal.inv_le_one.2 one_le_two) two_ne_zero
    simp only [List.length_append, List.length_singleton, mul_add, mul_one, pow_add]
    rw [← mul_add]
    calc (2⁻¹ : ℝ≥0∞) ^ (2 * x.length) * (2⁻¹ ^ 2 + 2⁻¹ ^ 2)
        ≤ 2⁻¹ ^ (2 * x.length) * (2⁻¹ + 2⁻¹) := by gcongr
      _ = 2⁻¹ ^ (2 * x.length) := by rw [ENNReal.inv_two_add_inv_two, mul_one]
  exact ⟨T, fun x => congrFun hT x⟩

end SOA.Solomonoff
