import SOA.Solomonoff.Measure

/-!
# A universal monotone machine exists

`universalMachine α` reads a self-delimiting header `1^k 0` naming a `Nat.Partrec.Code`, then
treats the rest `r` of its input as the input of the machine that code describes. Its output is
built by recursion on `r`, one input bit at a time. At input length `m` it runs the code for `m`
steps on the prefix of `r` of length `(unpair m).1` (a dovetailing: every prefix length is
revisited with an unbounded step budget). If that run halts with a list `y` extending the current
output, `y` becomes the output; otherwise the output is kept. Monotonicity therefore holds for
every code by construction, and for a code of a genuine monotone machine `T` every value
`T.run q` is eventually reached, while the output never leaves `T`'s own output.

## Main definitions

* `universalMachine α : MonoMachine α`, built from `UMachine.urun`, a fold of `UMachine.step`
  over the input; the whole run function is primitive recursive (`UMachine.urun_primrec`).

## Main results

* `universalMachine_simulates`: `universalMachine α` simulates `T` after `header (encode c)`
  for every code `c` of `T.run` (one exists: `UMachine.exists_code`).
* `universalMachine_universal`, `exists_universal`: universal monotone machines exist, for every
  primcodable output alphabet. The class of universal machines is therefore not empty, and it is
  not everything: `not_universal_of_run_eq_nil` (in `SOA.Solomonoff.Combinators`) shows a
  silent machine is not universal.

Reference: monotone machines and the universal semimeasure, Zvonkin–Levin (1970). The
construction is the usual dovetailing over codes, here with `Nat.Partrec.Code.evaln`.
-/

namespace SOA.Solomonoff

open Nat.Partrec Encodable Denumerable

variable {α : Type} [Primcodable α]

/-! ### Tape prefixes -/

theorem Tape.take_succ (ω : Tape) (n : ℕ) : ω.take (n + 1) = ω.take n ++ [ω n] := by
  rw [Tape.take, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem Tape.take_take (ω : Tape) {n m : ℕ} (h : n ≤ m) : (ω.take m).take n = ω.take n := by
  have := List.prefix_iff_eq_take.1 (ω.take_prefix_take h)
  rwa [Tape.length_take, eq_comm] at this

namespace UMachine

/-! ### The machine -/

/-- Self-delimiting header naming the code with number `k`. -/
def header (k : ℕ) : List Bool := List.replicate k true ++ [false]

/-- Run code number `k` for `m` steps on input `q`, decoding a halting result as a list. -/
def cand (k m : ℕ) (q : List Bool) : Option (List α) :=
  (Code.evaln m (ofNat Code k) (encode q)).bind (decode (α := List α))

/-- One simulation step on the input `r` read so far (after the header): at budget `|r|`, try
the prefix of length `(unpair |r|).1`, and adopt its result only if it extends `out`. -/
def simStep (k : ℕ) (r : List Bool) (out : List α) : List α :=
  Option.casesOn (cand (α := α) k r.length (r.take r.length.unpair.1)) out fun y =>
    if encode (y.take out.length) = encode out then y else out

/-- Machine state: (header count, still in header?, simulated input, output). -/
abbrev State (α : Type) := ℕ × Bool × List Bool × List α

/-- Transition on one input bit. -/
def step (s : State α) (b : Bool) : State α :=
  bif s.2.1 then (bif b then (s.1 + 1, true, s.2.2.1, s.2.2.2) else (s.1, false, s.2.2.1, s.2.2.2))
  else (s.1, false, s.2.2.1 ++ [b], simStep s.1 (s.2.2.1 ++ [b]) s.2.2.2)

/-- Initial state. -/
def init : State α := (0, true, [], [])

/-- The universal machine's run function. -/
def urun (p : List Bool) : List α := (p.foldl step (init (α := α))).2.2.2

/-! ### Monotonicity -/

theorem simStep_extends (k : ℕ) (r : List Bool) (out : List α) : out <+: simStep k r out := by
  unfold simStep
  rcases cand (α := α) k r.length (r.take r.length.unpair.1) with - | y
  · exact List.prefix_rfl
  · dsimp only
    split_ifs with h
    · have := List.take_prefix out.length y
      rwa [encode_injective h] at this
    · exact List.prefix_rfl

theorem step_extends (s : State α) (b : Bool) : s.2.2.2 <+: (step s b).2.2.2 := by
  unfold step
  cases s.2.1 <;> cases b <;> simp [simStep_extends]

theorem foldl_extends (s : State α) (t : List Bool) : s.2.2.2 <+: (t.foldl step s).2.2.2 := by
  induction t generalizing s with
  | nil => exact List.prefix_rfl
  | cons b t ih => exact (step_extends s b).trans (ih _)

theorem urun_mono (p q : List Bool) (h : p <+: q) : urun (α := α) p <+: urun q := by
  obtain ⟨t, rfl⟩ := h
  unfold urun
  rw [List.foldl_append]
  exact foldl_extends _ t

/-! ### Computability -/

theorem cand_primrec :
    Primrec fun a : ℕ × ℕ × List Bool => cand (α := α) a.1 a.2.1 a.2.2 := by
  unfold cand
  refine Primrec.option_bind
    (Code.primrec_evaln.comp
      ((Primrec.pair (Primrec.fst.comp Primrec.snd) ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.decode.comp Primrec.snd).to₂

theorem simStep_primrec :
    Primrec fun a : ℕ × List Bool × List α => simStep a.1 a.2.1 a.2.2 := by
  unfold simStep
  have hr : Primrec fun a : ℕ × List Bool × List α => a.2.1 := Primrec.fst.comp Primrec.snd
  have hout : Primrec fun a : ℕ × List Bool × List α => a.2.2 := Primrec.snd.comp Primrec.snd
  have hlen := Primrec.list_length.comp hr
  refine Primrec.option_casesOn
    (cand_primrec.comp (Primrec.fst.pair (hlen.pair
      (Primrec.list_take.comp (Primrec.fst.comp (Primrec.unpair.comp hlen)) hr)))) hout ?_
  refine Primrec.ite ?_ Primrec.snd (hout.comp Primrec.fst)
  exact Primrec.eq.comp
    (Primrec.encode.comp (Primrec.list_take.comp
      (Primrec.list_length.comp (hout.comp Primrec.fst)) Primrec.snd))
    (Primrec.encode.comp (hout.comp Primrec.fst))

theorem step_primrec : Primrec₂ (step (α := α)) := by
  unfold step
  have hs : Primrec fun a : State α × Bool => a.1 := Primrec.fst
  have hb : Primrec fun a : State α × Bool => a.2 := Primrec.snd
  have hk := Primrec.fst.comp hs
  have hh := Primrec.fst.comp (Primrec.snd.comp hs)
  have hr := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have ho := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hr' := Primrec.list_concat.comp hr hb
  refine Primrec.cond hh
    (Primrec.cond hb
      ((Primrec.succ.comp hk).pair ((Primrec.const true).pair (hr.pair ho)))
      (hk.pair ((Primrec.const false).pair (hr.pair ho))))
    (hk.pair ((Primrec.const false).pair (hr'.pair
      (simStep_primrec.comp (hk.pair (hr'.pair ho))))))

theorem urun_primrec : Primrec (urun (α := α)) := by
  unfold urun
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.list_foldl Primrec.id (Primrec.const init) (step_primrec.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)))

/-! ### Running after a header -/

theorem foldl_header (n k : ℕ) (r : List Bool) (o : List α) :
    (header k).foldl step ((n, true, r, o) : State α) = (n + k, false, r, o) := by
  induction k generalizing n with
  | zero => simp [header, step]
  | succ k ih =>
    rw [header, List.replicate_succ, List.cons_append, List.foldl_cons]
    have : step ((n, true, r, o) : State α) true = (n + 1, true, r, o) := by simp [step]
    rw [this, ← header, ih]; congr 1; omega

theorem foldl_sim (k : ℕ) (w : List Bool) :
    ∃ o : List α, w.foldl step ((k, false, [], []) : State α) = (k, false, w, o) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], rfl⟩
  | append_singleton w b ih =>
    obtain ⟨o, ho⟩ := ih
    exact ⟨simStep k (w ++ [b]) o, by rw [List.foldl_append, ho]; simp [step]⟩

theorem urun_header_append (k : ℕ) (w : List Bool) :
    urun (α := α) (header k ++ w) = (w.foldl step ((k, false, [], []) : State α)).2.2.2 := by
  rw [urun, List.foldl_append, init, foldl_header, Nat.zero_add]

theorem urun_header (k : ℕ) : urun (α := α) (header k) = [] := by
  simpa using urun_header_append (α := α) k []

theorem urun_header_concat (k : ℕ) (w : List Bool) (b : Bool) :
    urun (α := α) (header k ++ (w ++ [b])) = simStep k (w ++ [b]) (urun (header k ++ w)) := by
  rw [urun_header_append, urun_header_append, List.foldl_append]
  obtain ⟨o, ho⟩ := foldl_sim (α := α) k w
  rw [ho]; simp [step]

/-! ### Simulating a given machine -/

section Simulation

variable (T : MonoMachine α)

/-- `T.run` as a function on codes: decode a list of bits, run `T`, encode the output. -/
def runCode (n : ℕ) : ℕ := encode (T.run ((decode (α := List Bool) n).getD []))

theorem runCode_computable : Computable (runCode T) :=
  Computable.encode.comp (T.comp.comp (Computable.option_getD Computable.decode
    (Computable.const [])))

theorem exists_code : ∃ c : Code, ∀ n, Code.eval c n = Part.some (runCode T n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (runCode_computable T).partrec)
  exact ⟨c, fun n => by rw [hc]; rfl⟩

variable {T} {c : Code} (hc : ∀ n, Code.eval c n = Part.some (runCode T n))
include hc

theorem cand_sound {m : ℕ} {q : List Bool} {y : List α} (h : cand (encode c) m q = some y) :
    y = T.run q := by
  unfold cand at h
  rw [ofNat_encode, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, hy⟩ := h
  have := Code.evaln_sound hx
  rw [hc, Part.mem_some_iff, runCode, encodek, Option.getD_some] at this
  subst this
  rw [encodek] at hy
  exact (Option.some_injective _ hy).symm

theorem cand_complete (q : List Bool) :
    ∃ s, ∀ m, s ≤ m → cand (encode c) m q = some (T.run q) := by
  have hmem : encode (T.run q) ∈ Code.eval c (encode q) := by
    rw [hc, Part.mem_some_iff, runCode, encodek, Option.getD_some]
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  refine ⟨s, fun m hm => ?_⟩
  have := Code.evaln_mono hm hs
  unfold cand
  rw [ofNat_encode, Option.mem_def.1 this, Option.bind_some, encodek]

theorem sim_prefix (w : List Bool) : urun (α := α) (header (encode c) ++ w) <+: T.run w := by
  induction w using List.reverseRecOn with
  | nil => rw [List.append_nil, urun_header]; exact List.nil_prefix
  | append_singleton w b ih =>
    rw [urun_header_concat]
    have hw : T.run w <+: T.run (w ++ [b]) := T.mono _ _ (List.prefix_append _ _)
    unfold simStep
    rcases hcand : cand (α := α) (encode c) (w ++ [b]).length
      ((w ++ [b]).take (w ++ [b]).length.unpair.1) with - | y
    · exact ih.trans hw
    · dsimp only
      split_ifs
      · rw [cand_sound hc hcand]; exact T.mono _ _ (List.take_prefix _ _)
      · exact ih.trans hw

theorem sim_complete (ω : Tape) (n : ℕ) :
    ∃ m, T.run (ω.take n) <+: urun (α := α) (header (encode c) ++ ω.take m) := by
  obtain ⟨s, hs⟩ := cand_complete hc (ω.take n)
  have hsm : s + 1 ≤ Nat.pair n (s + 1) := Nat.right_le_pair _ _
  obtain ⟨m', hm⟩ : ∃ m', Nat.pair n (s + 1) = m' + 1 := ⟨Nat.pair n (s + 1) - 1, by omega⟩
  have hnm : n ≤ m' + 1 := hm ▸ Nat.left_le_pair _ _
  refine ⟨m' + 1, ?_⟩
  rw [Tape.take_succ, urun_header_concat]
  have hlen : (ω.take m' ++ [ω m']).length = m' + 1 := by simp [Tape.length_take]
  have hun : (m' + 1).unpair.1 = n := by rw [← hm, Nat.unpair_pair]
  have hq : (ω.take m' ++ [ω m']).take n = ω.take n := by
    rw [← Tape.take_succ, Tape.take_take ω hnm]
  have hy : cand (α := α) (encode c) (ω.take m' ++ [ω m']).length
      ((ω.take m' ++ [ω m']).take (ω.take m' ++ [ω m']).length.unpair.1) =
      some (T.run (ω.take n)) := by
    rw [hlen, hun, hq]; exact hs _ (by omega)
  unfold simStep
  rw [hy]
  dsimp only
  split_ifs with h
  · exact List.prefix_rfl
  · -- the current output and `T.run (ω.take n)` are both prefixes of `T.run (ω.take (m' + 1))`
    have h1 : urun (α := α) (header (encode c) ++ ω.take m') <+: T.run (ω.take (m' + 1)) :=
      (sim_prefix hc _).trans (T.mono _ _ (Tape.take_prefix_take ω (Nat.le_succ m')))
    have h2 : T.run (ω.take n) <+: T.run (ω.take (m' + 1)) :=
      T.mono _ _ (Tape.take_prefix_take ω hnm)
    rcases le_total (urun (α := α) (header (encode c) ++ ω.take m')).length
      (T.run (ω.take n)).length with hl | hl
    · exfalso; apply h
      rw [← List.prefix_iff_eq_take.1 (List.prefix_of_prefix_length_le h1 h2 hl)]
    · exact List.prefix_of_prefix_length_le h2 h1 hl

end Simulation

end UMachine

open UMachine in
/-- The universal monotone machine over output alphabet `α`. -/
def universalMachine (α : Type) [Primcodable α] : MonoMachine α where
  run := urun
  mono := urun_mono
  comp := urun_primrec.to_comp

open UMachine in
/-- `universalMachine α` simulates `T` after the header naming any code of `T.run`. -/
theorem universalMachine_simulates (T : MonoMachine α) {c : Code}
    (hc : ∀ n, Code.eval c n = Part.some (runCode T n)) :
    Simulates (universalMachine α) T (header (encode c)) := by
  intro ω h
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, hn.trans ?_⟩
    have hpre : (Tape.prepend (header (encode c)) ω).take n <+:
        (Tape.prepend (header (encode c)) ω).take ((header (encode c)).length + n) :=
      Tape.take_prefix_take _ (Nat.le_add_left _ _)
    have := (universalMachine α).mono _ _ hpre
    rw [Tape.take_prepend_add] at this
    exact this.trans (sim_prefix hc _)
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := sim_complete hc ω n
    refine ⟨(header (encode c)).length + m, ?_⟩
    change h <+: urun _
    rw [Tape.take_prepend_add]
    exact hn.trans hm

theorem universalMachine_universal (α : Type) [Primcodable α] :
    Universal (universalMachine α) := by
  intro T
  obtain ⟨c, hc⟩ := UMachine.exists_code T
  exact ⟨_, universalMachine_simulates T hc⟩

theorem exists_universal (α : Type) [Primcodable α] : ∃ U : MonoMachine α, Universal U :=
  ⟨universalMachine α, universalMachine_universal α⟩

end SOA.Solomonoff
