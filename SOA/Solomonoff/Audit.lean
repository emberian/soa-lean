import SOA.Solomonoff.Combinators

/-!
# Audit: `Universal` is neither empty nor trivial

Root-owned audit of the frozen predicate `Universal`.

* `silent_not_universal`: the machine that never outputs anything is not universal (it cannot
  simulate `alwaysTrue`), so `Universal` is not satisfied by every machine.
* `universalMachine_universal` (in `Universal.lean`) gives a machine that is universal, so
  statements of the form "for every universal `U`" are not vacuous.
-/

namespace SOA.Solomonoff

/-- The machine that never outputs anything (`silentMachine` over `Bool`). -/
def silent : MonoMachine Bool := silentMachine Bool

/-- The machine that outputs `[true]` on every input. -/
def alwaysTrue : MonoMachine Bool :=
  ⟨fun _ => [true], fun _ _ _ => List.prefix_refl _, Computable.const _⟩

theorem silent_not_universal : ¬ Universal silent := by
  intro hU
  obtain ⟨c, hc⟩ := hU alwaysTrue
  obtain ⟨n, hn⟩ := (hc (fun _ => false) [true]).mpr ⟨0, List.prefix_refl _⟩
  exact List.cons_ne_nil _ _ (List.prefix_nil.1 hn)

/-- The positive side: a universal machine over `Bool` exists, and it is not the silent one. -/
example : Universal (universalMachine Bool) ∧ ¬ Universal silent :=
  ⟨universalMachine_universal Bool, silent_not_universal⟩

end SOA.Solomonoff
