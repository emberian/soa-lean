# Lane B (universal): notes

Status: DONE. `SOA/Solomonoff/Universal.lean` compiles with no errors/warnings
(`lake env lean SOA/Solomonoff/Universal.lean`), no sorry/axiom/native_decide.

## Construction (`SOA.Solomonoff.UMachine`)
- Header `header k = replicate k true ++ [false]`.
- State `ℕ × Bool × List Bool × List α` = (header count, in header?, simulated input r, output);
  `urun p = (p.foldl step init).2.2.2`. Header bits never change the output.
- After the header, each new bit (input r of length m) runs `simStep`: dovetailed check of the
  single prefix `r.take (unpair m).1` with `evaln m (ofNat Code k)`; decoded result `y` replaces
  the output iff it extends it (tested as `encode (y.take out.length) = encode out`, so no
  `DecidableEq α` needed). Deviation from brief: one candidate per step (via `unpair`) instead of
  all prefixes; every prefix length is still revisited with unbounded budget.
- Monotone for every code by construction (`step_extends`, `foldl_extends`).
- Whole run function is `Primrec` (`urun_primrec`), hence `Computable` -- no gap.

## Proved (all `#print axioms`: propext, Classical.choice, Quot.sound)
- `def universalMachine (α) [Primcodable α] : MonoMachine α`
- `theorem universalMachine_simulates (T : MonoMachine α) {c : Code}
    (hc : ∀ n, Code.eval c n = Part.some (runCode T n)) :
    Simulates (universalMachine α) T (header (encode c))`
  (`hc` is satisfiable for every T: `UMachine.exists_code T`.)
- `theorem universalMachine_universal (α) [Primcodable α] : Universal (universalMachine α)`
- `theorem exists_universal (α : Type) [Primcodable α] : ∃ U : MonoMachine α, Universal U`
- Helpers: `Tape.length_take`, `Tape.take_succ`, `Tape.take_take`, `Tape.take_prefix`,
  `Tape.take_prepend` (in `SOA.Solomonoff`; root: watch for name clashes with other lanes).
