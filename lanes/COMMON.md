# Common rules for every Solomonoff lane (read fully)

Project: /Users/ember/dev/armstrong-soa (Lean 4.36.0, Mathlib v4.36.0 already in .lake, DO NOT run
`lake update`, `lake exe cache get`, or anything that rebuilds Mathlib).

Goal of the whole swarm: a rigorous, sorry-free formalisation of Solomonoff's universal
semimeasure strong enough to state and prove facts about Stuart Armstrong's SOA
(source/post.md). Background: README.md, SOA.lean, SOA/General.lean (already green).

## Frozen interface
/Users/ember/dev/armstrong-soa/SOA/Solomonoff/Basic.lean is FROZEN. Read it first; build only
against its real definitions (`Tape`, `coin`, `tapeMeasure`, `Tape.take`, `Tape.prepend`,
`MonoMachine`, `Produces`, `M`, `cond`, `Simulates`, `Universal`). If a definition there is
wrong or blocks you, STOP and report to the root with the exact problem; do not work around it
with a parallel definition.

## Bar
- No `sorry`, no `admit`, no new `axiom`, no `native_decide`. Finish with
  `#print axioms` on your headline theorems (only propext, Classical.choice, Quot.sound).
- No vacuous statements: no hypotheses that are unsatisfiable or that assume the conclusion,
  no `P → P`. If you need an assumption, say why it holds for the intended instances.
- Do not weaken a target theorem to make it provable without telling the root. A smaller true
  theorem reported honestly beats a large one with a hidden escape hatch.
- Search Mathlib before proving anything generic: `grep -rn` in
  /Users/ember/dev/armstrong-soa/.lake/packages/mathlib/Mathlib.

## Building (shared machine, already under load)
- Check your own file with `cd /Users/ember/dev/armstrong-soa && lake env lean SOA/Solomonoff/<YourFile>.lean`.
  To import another lane's module, first `lake build SOA.Solomonoff.<Module>` (only that module).
- Never run a bare `lake build` of the whole project. One Lean process at a time from your lane.
- Tee long output to a file under your lane notes dir instead of re-running to grep.
- Only create/edit the files your brief assigns you. Other lanes edit other files in this same
  directory concurrently. Never `git stash`, never `git add -A`, do not commit.

## Stopping processes: PID file or nothing (incident 2026-10-10)
A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **A process you started is stopped by the PID in its PID file**, and only that. Every detached job
  writes one (`nohup ... & echo $! > job.pid`). No PID file, no kill: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.

## Disk
If disk space runs low: stop writing, report, wait. Never delete anything you did not create.

## Reporting
Keep notes in /Users/ember/dev/armstrong-soa/lanes/<lane>.md as you go. Final report: the
exact theorem statements you proved (pasted), file paths, `#print axioms` output, and what
you could not do and why.
