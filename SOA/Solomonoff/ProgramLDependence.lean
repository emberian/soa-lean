import SOA.Solomonoff.PrefixUniversal
import SOA.Solomonoff.LDependence
import SOA.Solomonoff.Complexity

/-!
# Universality does not pin down Armstrong's `P_L` either

Armstrong's `P_L(h) = Σ_{q → h} 2^{-|q|}` lives in the class of program-then-stream machines
(`IsProgramMachine`), and no such machine is `Universal` in the frozen sense
(`IsProgramMachine.not_universal`). The right notion there is `ProgramUniversal`: simulating
every program-then-stream machine. `prefixUniversalMachine` is program-universal
(`prefixUniversalMachine_programUniversal`). This file shows that within this class, as in the
monotone class (`universal_cond_unconstrained`), universality leaves one-shot conditional
predictions completely free.

## Main results

* `isProgramMachine_switch`, `isPrefixFree_switchPrograms`: the switch of two
  program-then-stream machines (read `k` bits; all zeros: run `U` on the rest, otherwise `D`)
  is a program-then-stream machine over a prefix-free program set, so its `M` is a `P_L`
  (`M_switch_eq_tsum`).
* `switch_programUniversal`: it is program-universal when `U` is.
* `programUniversal_cond_unconstrained`: for every program-then-stream machine `D` over a
  prefix-free set and every `h` with `M D h ≠ 0`, the machines
  `switch k (prefixUniversalMachine α) D` are program-universal program-then-stream machines
  over prefix-free languages, and their conditional predictions after `h` tend to `D`'s.
* `not_programUniversal_silent`: program-universality is not trivial.

## What this says, and what it does not

The theorem holds for **every** target `D`. Take `D` to be the constant machine that outputs
`[a, b]` (`isProgramMachine_const`): then `cond D [a] [b] = 1`, and there are program-universal
languages `L` whose `P_L(b | a)` is as close to `1` as we like
(`programUniversal_cond_tendsto_one`); with another `D`, as close to `0`. So the result is
not about anthropics in particular, and in particular it is not evidence for halfer or thirder
answers: it says that universality (in either class) does not constrain *one-shot* conditional
predictions at all. Any argument that SOA gives a definite answer to a single anthropic
question must constrain `L` beyond universality. The same holds for the monotone-class
theorem `universal_cond_unconstrained` used in `Incubator.lean`.

References: monotone machines, Zvonkin–Levin (1970); Armstrong's `P_L`, `source/post.md`.
-/

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-! ### Program-universality -/

/-- `U` simulates every program-then-stream machine. -/
def ProgramUniversal (U : MonoMachine α) : Prop :=
  ∀ (T : MonoMachine α) (D : Set (List Bool)) (out : List Bool → ℕ → List α),
    IsProgramMachine T D out → ∃ c, Simulates U T c

theorem prefixUniversalMachine_programUniversal :
    ProgramUniversal (prefixUniversalMachine α) :=
  fun _ _ _ hT => prefixUniversalMachine_simulates hT

theorem Universal.programUniversal {U : MonoMachine α} (hU : Universal U) :
    ProgramUniversal U :=
  fun T _ _ _ => hU T

/-- A machine that simulates a program-universal machine is program-universal. -/
theorem Simulates.programUniversal {U V : MonoMachine α} {c : List Bool}
    (hUV : Simulates U V c) (hV : ProgramUniversal V) : ProgramUniversal U := by
  intro T D out hT
  obtain ⟨d, hd⟩ := hV T D out hT
  exact ⟨c ++ d, hUV.trans hd⟩

theorem switch_programUniversal (k : ℕ) {U : MonoMachine α} (D : MonoMachine α)
    (hU : ProgramUniversal U) : ProgramUniversal (switch k U D) :=
  (switch_simulates k U D).programUniversal hU

/-! ### Constant machines are program-then-stream machines -/

theorem isProgramMachine_const (h : List α) :
    IsProgramMachine (MonoMachine.const h) {[]} (fun _ _ => h) := by
  intro p
  refine ⟨fun _ _ _ => rfl, fun H => absurd List.nil_prefix (H [] rfl)⟩

theorem isPrefixFree_singleton_nil : IsPrefixFree ({[]} : Set (List Bool)) := by
  intro x hx y hy _
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

theorem M_const {h x : List α} (hx : x <+: h) : M (MonoMachine.const h) x = 1 := by
  have : Produces (MonoMachine.const h) x = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨0, hx⟩
  rw [M, this, measure_univ]

/-- Program-universality is not trivial: the silent machine cannot simulate a constant one. -/
theorem not_programUniversal_silent [Inhabited α] : ¬ ProgramUniversal (silentMachine α) := by
  intro hU
  obtain ⟨c, hc⟩ := hU _ _ _ (isProgramMachine_const [default])
  obtain ⟨n, hn⟩ := (hc (fun _ => false) [default]).2 ⟨0, List.prefix_rfl⟩
  exact List.cons_ne_nil _ _ (List.prefix_nil.1 hn)

/-! ### The switch of two program-then-stream machines -/

/-- Programs of the switch machine: `k` bits, then a program of `U` (after `k` zeros) or of
`D` (after any other `k` bits). -/
def switchPrograms (k : ℕ) (DU DD : Set (List Bool)) : Set (List Bool) :=
  {p | k ≤ p.length ∧ p.drop k ∈ (if p.take k = List.replicate k false then DU else DD)}

/-- Streams of the switch machine's programs. -/
def switchOut (k : ℕ) (outU outD : List Bool → ℕ → List α) (p : List Bool) (n : ℕ) : List α :=
  if p.take k = List.replicate k false then outU (p.drop k) n else outD (p.drop k) n

theorem isPrefixFree_switchPrograms (k : ℕ) {DU DD : Set (List Bool)} (hU : IsPrefixFree DU)
    (hD : IsPrefixFree DD) : IsPrefixFree (switchPrograms k DU DD) := by
  intro x ⟨hxk, hx⟩ y ⟨_, hy⟩ hxy
  have htake : y.take k = x.take k := by
    obtain ⟨t, rfl⟩ := hxy
    exact List.take_append_of_le_length hxk
  have hdrop : x.drop k <+: y.drop k := by
    obtain ⟨t, rfl⟩ := hxy
    rw [List.drop_append_of_le_length hxk]
    exact List.prefix_append _ _
  rw [htake] at hy
  have : x.drop k = y.drop k := by
    split_ifs at hx hy
    · exact hU _ hx _ hy hdrop
    · exact hD _ hx _ hy hdrop
  rw [← List.take_append_drop k x, ← List.take_append_drop k y, htake, this]

theorem isProgramMachine_switch (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) :
    IsProgramMachine (switch k U D) (switchPrograms k DU DD) (switchOut k outU outD) := by
  intro p
  constructor
  · rintro q ⟨hqk, hq⟩ hqp
    have hpk : k ≤ p.length := hqk.trans hqp.length_le
    have htake : p.take k = q.take k := by
      obtain ⟨t, rfl⟩ := hqp
      exact List.take_append_of_le_length hqk
    have hdrop : q.drop k <+: p.drop k := by
      obtain ⟨t, rfl⟩ := hqp
      rw [List.drop_append_of_le_length hqk]
      exact List.prefix_append _ _
    have hlen : (p.drop k).length - (q.drop k).length = p.length - q.length := by
      simp only [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop k p]
    rw [switch_run_append _ _ _ _ _ (by simp [hpk]), htake, ← hlen]
    unfold switchOut
    split_ifs with hz
    · simp only [hz, ite_true] at hq
      exact (hU _).1 _ hq hdrop
    · simp only [hz, ite_false] at hq
      exact (hD _).1 _ hq hdrop
  · intro H
    by_cases hpk : p.length < k
    · exact switch_run_of_lt _ _ _ _ hpk
    conv_lhs => rw [← List.take_append_drop k p]
    rw [switch_run_append _ _ _ _ _ (by simp; omega)]
    have hmem : ∀ r, (r ∈ (if p.take k = List.replicate k false then DU else DD)) →
        ¬ r <+: p.drop k := by
      intro r hr hrp
      refine H (p.take k ++ r) ⟨by simp; omega, ?_⟩ ?_
      · have hl : (p.take k).length = k := by simp; omega
        rw [List.take_left' hl, List.drop_left' hl]
        exact hr
      · have := (List.prefix_append_right_inj (p.take k)).2 hrp
        rwa [List.take_append_drop] at this
    split_ifs with hz
    · exact (hU _).2 fun r hr => hmem r (by simpa [hz] using hr)
    · exact (hD _).2 fun r hr => hmem r (by simpa [hz] using hr)

open scoped Classical in
/-- The switch machine's `M` is Armstrong's `P_L` for the language `switchPrograms`. -/
theorem M_switch_eq_tsum (k : ℕ) {U D : MonoMachine α} {DU DD : Set (List Bool)}
    {outU outD : List Bool → ℕ → List α} (hU : IsProgramMachine U DU outU)
    (hD : IsProgramMachine D DD outD) (hDU : IsPrefixFree DU) (hDD : IsPrefixFree DD)
    {h : List α} (hh : h ≠ []) :
    M (switch k U D) h = ∑' q : switchPrograms k DU DD,
      if ∃ n, h <+: switchOut k outU outD q n then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length
      else 0 :=
  M_eq_tsum_of_programMachine (isPrefixFree_switchPrograms k hDU hDD)
    (isProgramMachine_switch k hU hD) hh

/-! ### The headline -/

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
        (𝓝 (cond D h h')) :=
  ⟨fun k => ⟨switch_programUniversal k D prefixUniversalMachine_programUniversal,
      isPrefixFree_switchPrograms k isPrefixFree_prefixUniversalPrograms hDD,
      isProgramMachine_switch k isProgramMachine_prefixUniversalMachine hD⟩,
    tendsto_cond_switch _ D h h' hM⟩

/-- The generic instance: for any letters `a`, `b`, program-universal languages predict `b`
after `a` with probability tending to `1`. -/
theorem programUniversal_cond_tendsto_one (a b : α) :
    (∀ k, ProgramUniversal (switch k (prefixUniversalMachine α) (MonoMachine.const [a, b]))) ∧
      Tendsto (fun k => cond (switch k (prefixUniversalMachine α) (MonoMachine.const [a, b]))
        [a] [b]) atTop (𝓝 1) := by
  have h1 : M (MonoMachine.const [a, b]) [a] = 1 := M_const ⟨[b], rfl⟩
  have h2 : cond (MonoMachine.const [a, b]) [a] [b] = 1 := by
    rw [cond, h1, M_const (h := [a, b]) (x := [a] ++ [b]) List.prefix_rfl, div_one]
  obtain ⟨hk, ht⟩ := programUniversal_cond_unconstrained (isProgramMachine_const [a, b])
    isPrefixFree_singleton_nil [a] [b] (by rw [h1]; exact one_ne_zero)
  rw [h2] at ht
  exact ⟨fun k => (hk k).1, ht⟩

end SOA.Solomonoff
