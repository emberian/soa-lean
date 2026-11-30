import SOA.Solomonoff.Basic

/-! Root-owned audit: the frozen `Universal` predicate is not trivially satisfiable. -/

namespace SOA.Solomonoff

/-- The machine that never outputs anything. -/
def silent : MonoMachine Bool := ⟨fun _ => [], fun _ _ _ => List.prefix_refl _, Computable.const _⟩

/-- The machine that outputs `[true]` on every input. -/
def alwaysTrue : MonoMachine Bool :=
  ⟨fun _ => [true], fun _ _ _ => List.prefix_refl _, Computable.const _⟩

theorem silent_not_universal : ¬ Universal silent := by
  intro hU
  obtain ⟨c, hc⟩ := hU alwaysTrue
  obtain ⟨n, hn⟩ := (hc (fun _ => false) [true]).mpr ⟨0, List.prefix_refl _⟩
  simp [silent] at hn

end SOA.Solomonoff
