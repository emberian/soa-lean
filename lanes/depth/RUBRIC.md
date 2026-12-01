# Depth review rubric (read-only review of /Users/ember/dev/armstrong-soa)

The owner's complaint: too many shallow theorems and things that just rename things. Faithfulness has been audited
already; you are judging DEPTH and VALUE. Be blunt.

For each module in your cluster, classify every headline theorem (the ones the README/docstrings advertise):
- D  deep: a genuine proof idea (construction, limit argument, combinatorics, a standard named theorem with real content, or a new result whose proof is not forced by the definitions).
- S  standard-but-shallow: correct and honestly named, but a few lines from the definitions or one Mathlib lemma.
- R  renaming / definitional: `rfl` or near-rfl, a definition unfolded, a hypothesis restated as a conclusion, an identity forced by how the objects were defined, or a numeric instance dressed up as a result.
- V  vacuous-ish: hypotheses rarely or never satisfiable in the intended case, or the conclusion trivially implied by a hypothesis.

Evidence: proof length, what the proof actually uses, and whether the DEFINITIONS were chosen so the theorem is trivial (that is the
key smell: a definition engineered to make the headline an unfolding).

Then per module: verdict KEEP (substantial) / DEEPEN (state the deep theorem that should replace the shallow one, concretely) /
MERGE (into which module) / DELETE (no value beyond what another module proves). Flag duplicated constructions and twin
definitions across the repo. Note where a "paper formalisation" is just arithmetic on a finite model that adds nothing beyond
checking the paper's numbers (that can still be worth keeping if it found an error; say which).

Output: a markdown report written to your assigned file, with a per-module table (module, #D/#S/#R/#V, verdict, one-line reason),
then the top 10 deepen-or-delete actions for your cluster ranked by value. Read the code, not the lane notes' self-assessment.
Do NOT edit the repo. You may run `lake env lean` on small check files in your own scratch subdir if needed (one Lean process
at a time; never a bare `lake build`).

## Stopping processes: PID file or nothing (incident 2026-10-10)
A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **A process you started is stopped by the PID in its PID file**, and only that. Every detached job
  writes one (`nohup ... & echo $! > job.pid`). No PID file, no kill: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.
