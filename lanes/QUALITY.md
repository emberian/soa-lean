# Quality bar for this development (Mathlib / AFP standard)

Every theorem we publish is something a referee could read and use without the
lane's notes. Concretely:

## Statements
- State the theorem a mathematician would want, at the generality the proof actually supports.
  Drop hypotheses the proof does not use; replace ad hoc encodings (`ℕ` for an alphabet,
  magic constants) with proper types and named definitions.
- Statements must be readable on their own: name the objects (`def`s with docstrings), avoid
  unfolding to raw arithmetic in the statement when a named quantity exists.
- Every hypothesis must be satisfiable by the intended instances, and the file must show it
  (an `example` or a lemma instantiating it). Every headline result gets one non-trivial
  instance or a negative test where a false variant is refuted.
- Prefer `ℝ≥0∞`/`ℝ` statements with clean side conditions over cross-multiplied identities.
- No result that is true only by `rfl` of a definition chosen to make it true, unless it is
  explicitly labelled as a definitional characterisation and a substantive lemma uses it.

## Proofs and code
- Mathlib naming conventions (lowerCamelCase defs, snake_case theorems with `_iff`, `_of_`,
  `_le_`, …), `@[simp]` only on genuine simp-normal-form lemmas.
- No non-terminal `simp` without `only` (squeeze it), no fragile `rw` chains on huge goals;
  factor helper lemmas instead.
- No deprecated Mathlib names, no linter warnings (unused variables/arguments, unused section
  variables). Run with `set_option linter.all true` locally on your files at the end and
  fix what is reasonable.
- Module docstring at the top of every file: what is defined, the main results by name, and
  the mathematical references (Solomonoff 1964, Zvonkin–Levin 1970, Li–Vitányi, Hutter
  2005; only cite what you have checked).
- No duplicated lemmas across files: reuse `SOA.Solomonoff.Measure` and the `Tape` API.

## Verification
- `lake env lean <file>` clean; `#print axioms` on headline theorems shows only
  `propext`, `Classical.choice`, `Quot.sound`.
- Before reporting, re-read every headline statement and ask: what observation would show
  this is not the theorem we claim? Write that test if it could actually fail.
