import SOA.Solomonoff.Universal

/-!
# Combinators on monotone machines

## Main definitions

* `switch k U D`: read `k` bits; if they are all `false` run `U` on the rest of the input,
  otherwise run `D` on the rest of the input.

## Main results

* `Simulates.trans`: simulation composes (prefixes concatenate), and `Simulates.universal`:
  anything that simulates a universal machine is universal.
* `switch_simulates`: `switch k U D` simulates `U` after `k` zeros, so `switch_universal`: it is
  universal whenever `U` is, whatever `D` is. `switch_universal_universalMachine` instantiates
  this with `universalMachine`, and `switch_not_universal` shows that the hypothesis on `U` is
  needed.
* `not_universal_of_run_eq_nil`: a silent machine is not universal, so `Universal` is not
  satisfied by every machine (`universalMachine_universal` shows it is satisfied by some).
-/

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-- Prepending `c ++ d` is prepending `d` and then `c`. -/
theorem Tape.prepend_append (c d : List Bool) (ω : Tape) :
    Tape.prepend (c ++ d) ω = Tape.prepend c (Tape.prepend d ω) := by
  funext i
  simp only [Tape.prepend, List.length_append, List.get_eq_getElem]
  by_cases hc : i < c.length
  · rw [dite_eq_left (by omega), dite_eq_left hc, List.getElem_append_left hc]
  · rw [dite_eq_right hc]
    by_cases hd : i < c.length + d.length
    · rw [dite_eq_left hd, dite_eq_left (by omega), List.getElem_append_right (by omega)]
    · rw [dite_eq_right hd, dite_eq_right (by omega)]
      congr 1
      omega

/-- The first `n ≤ c.length` bits of `c` prepended to `ω` are the first `n` bits of `c`. -/
theorem Tape.take_prepend_of_le (c : List Bool) (ω : Tape) {n : ℕ} (hn : n ≤ c.length) :
    (Tape.prepend c ω).take n = c.take n := by
  rw [← Tape.take_take _ hn, Tape.take_prepend]

/-- Simulation composes: prefixes concatenate. -/
theorem Simulates.trans {U V T : MonoMachine α} {c d : List Bool}
    (hUV : Simulates U V c) (hVT : Simulates V T d) : Simulates U T (c ++ d) := by
  intro ω h
  rw [Tape.prepend_append, hUV (Tape.prepend d ω) h, hVT ω h]

/-- A machine that simulates a universal machine is universal. -/
theorem Simulates.universal {U V : MonoMachine α} {c : List Bool}
    (hUV : Simulates U V c) (hV : Universal V) : Universal U := by
  intro T
  obtain ⟨d, hd⟩ := hV T
  exact ⟨c ++ d, hUV.trans hd⟩

/-- The run function of the switch machine. -/
def switchRun (k : ℕ) (U D : MonoMachine α) (p : List Bool) : List α :=
  if p.length < k then []
  else if p.take k = List.replicate k false then U.run (p.drop k)
  else D.run (p.drop k)

theorem switchRun_mono (k : ℕ) (U D : MonoMachine α) (p q : List Bool) (hpq : p <+: q) :
    switchRun k U D p <+: switchRun k U D q := by
  unfold switchRun
  by_cases hp : p.length < k
  · rw [ite_eq_left hp]; exact List.nil_prefix
  · have hq : ¬ q.length < k := by
      have := hpq.length_le; omega
    have htake : p.take k = q.take k := by
      obtain ⟨t, rfl⟩ := hpq
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : p.drop k <+: q.drop k := by
      obtain ⟨t, rfl⟩ := hpq
      rw [List.drop_append_of_le_length (by omega)]
      exact List.prefix_append _ _
    rw [ite_eq_right hp, ite_eq_right hq, htake]
    split_ifs
    · exact U.mono _ _ hdrop
    · exact D.mono _ _ hdrop

theorem switchRun_computable (k : ℕ) (U D : MonoMachine α) :
    Computable (switchRun k U D) := by
  have hlt : Computable fun p : List Bool => decide (p.length < k) :=
    (Primrec.nat_lt.decide.comp Primrec.list_length (Primrec.const k)).to_comp
  have heq : Computable fun p : List Bool => decide (p.take k = List.replicate k false) :=
    (Primrec.eq.decide.comp (Primrec.list_take.comp (Primrec.const k) Primrec.id)
      (Primrec.const (List.replicate k false))).to_comp
  have hdrop : Computable fun p : List Bool => p.drop k :=
    (Primrec.list_drop.comp (Primrec.const k) Primrec.id).to_comp
  refine (Computable.cond hlt (Computable.const []) (Computable.cond heq
    (U.comp.comp hdrop) (D.comp.comp hdrop))).of_eq ?_
  intro p
  unfold switchRun
  by_cases h1 : p.length < k
  · simp [h1]
  · by_cases h2 : p.take k = List.replicate k false
    · simp [h1, h2]
    · simp [h1, h2]

/-- The switch machine: after `k` zeros run `U`, after any other `k` bits run `D`. -/
def switch (k : ℕ) (U D : MonoMachine α) : MonoMachine α where
  run := switchRun k U D
  mono := switchRun_mono k U D
  comp := switchRun_computable k U D

theorem switch_run (k : ℕ) (U D : MonoMachine α) (p : List Bool) :
    (switch k U D).run p = switchRun k U D p := rfl

/-- On `c ++ q` with `c` of length `k`, the switch machine dispatches on `c` and runs on `q`. -/
theorem switch_run_append (k : ℕ) (U D : MonoMachine α) (c q : List Bool) (hc : c.length = k) :
    (switch k U D).run (c ++ q) =
      if c = List.replicate k false then U.run q else D.run q := by
  subst hc
  simp [switch_run, switchRun]

theorem switch_run_of_lt (k : ℕ) (U D : MonoMachine α) (p : List Bool) (hp : p.length < k) :
    (switch k U D).run p = [] := by
  simp [switch_run, switchRun, hp]

/-- The switch machine simulates `U` after `k` zeros. -/
theorem switch_simulates (k : ℕ) (U D : MonoMachine α) :
    Simulates (switch k U D) U (List.replicate k false) := by
  intro ω h
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [Tape.take_prepend_of_le _ _ (by simp; omega), switch_run_of_lt _ _ _ _
        (by simp; omega)] at hn
      rw [List.prefix_nil.1 hn]
      exact ⟨0, List.nil_prefix⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      have := Tape.take_prepend_add (List.replicate k false) ω m
      rw [List.length_replicate] at this
      rw [this, switch_run_append _ _ _ _ _ (List.length_replicate ..), ite_eq_left rfl] at hn
      exact ⟨m, hn⟩
  · rintro ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    have := Tape.take_prepend_add (List.replicate k false) ω m
    rw [List.length_replicate] at this
    rw [this, switch_run_append _ _ _ _ _ (List.length_replicate ..), ite_eq_left rfl]
    exact hm

/-- Every switch machine built on a universal `U` is universal. -/
theorem switch_universal (k : ℕ) {U : MonoMachine α} (D : MonoMachine α) (hU : Universal U) :
    Universal (switch k U D) :=
  (switch_simulates k U D).universal hU

/-- An instance of `switch_universal`: `switch k` on the universal machine. -/
theorem switch_universal_universalMachine (k : ℕ) (D : MonoMachine α) :
    Universal (switch k (universalMachine α) D) :=
  switch_universal k D (universalMachine_universal α)

/-! ### Silent machines -/

/-- The machine that never outputs anything. -/
def silentMachine (α : Type) [Primcodable α] : MonoMachine α :=
  ⟨fun _ => [], fun _ _ _ => List.prefix_rfl, Computable.const _⟩

/-- A machine that never writes anything simulates no machine that writes on the empty input. -/
theorem not_simulates_of_run_eq_nil {U T : MonoMachine α} {c : List Bool}
    (hU : ∀ p, U.run p = []) (hT : T.run [] ≠ []) : ¬ Simulates U T c := fun hc => by
  have h0 : Tape.take (fun _ => false) 0 = [] := by simp [Tape.take]
  obtain ⟨n, hn⟩ := (hc (fun _ => false) (T.run [])).2 ⟨0, by simp only [h0, List.prefix_refl]⟩
  rw [hU] at hn
  exact hT (List.prefix_nil.1 hn)

/-- **`Universal` is not trivial.** Over a nonempty alphabet a machine that never writes anything
is not universal: it cannot simulate a machine that writes a letter at once. With
`universalMachine_universal`, statements "for every universal `U`" are neither vacuous nor about
every machine. -/
theorem not_universal_of_run_eq_nil [Inhabited α] {U : MonoMachine α} (hU : ∀ p, U.run p = []) :
    ¬ Universal U := fun h =>
  let ⟨_, hc⟩ := h ⟨fun _ => [default], fun _ _ _ => List.prefix_rfl, Computable.const _⟩
  not_simulates_of_run_eq_nil hU (List.cons_ne_nil _ _) hc

/-- The universality hypothesis of `switch_universal` is needed: switching between two silent
machines gives a silent machine. -/
theorem switch_not_universal (k : ℕ) [Inhabited α] :
    ¬ Universal (switch k (silentMachine α) (silentMachine α)) :=
  not_universal_of_run_eq_nil fun _ => by simp only [switch_run, switchRun, silentMachine, ite_self]

end SOA.Solomonoff
