# Wave 3 charter (binding; extends lanes/WAVE2.md, read that too)

The depth review (lanes/depth/*.md) found too many shallow theorems and renamings. Wave 3 is DEPTH:
every lane targets results whose proofs carry a real idea. Rules on top of WAVE2.md:

- **No shallow wrappers.** No conjunctions of earlier lemmas as headlines, no definitions engineered so
  the headline is an unfolding, no numeric instances dressed as results (instances go in an Examples
  section as non-vacuity witnesses). If a target turns out to be shallow once set up, say so and go
  for the next deeper statement.
- **Literature first,** verified citations, sources saved under source/<topic>/ (git-ignored).
- **Git:** do NOT `git add`, `git rm` or commit. Other lanes share the working tree and index. Build
  your modules by name (`lake build SOA.X.Y`), one Lean process at a time, never a bare `lake build`.
  New files only, unless your brief explicitly assigns an existing file. If you must change a
  signature another module uses, fix its importers and say so in your report.
- **Report:** exact headline statements, depth self-assessment (D/S/R per headline, per
  lanes/depth/RUBRIC.md), what is genuinely new vs. known (with citations), what remains.

## Stopping processes: PID file or nothing (incident 2026-10-10)
A subagent ran `pkill -f "cat" -u ember` to clear its own stuck `cat`. `-f` matches the whole
command line, every app lives under `/Appli**cat**ions`, and 44 of my apps and agents got SIGTERM.
- **Never kill by pattern.** No `pkill -f <anything>`, no `pkill -x <bare word>`, no `killall`, no `kill -u`.
- **A process you started is stopped by the PID in its PID file**, and only that. Every detached job
  writes one (`nohup ... & echo $! > job.pid`). No PID file, no kill: tell me instead.
- If you must look first, `pgrep -fl` and read the list; it is never the argument to a kill.
- Every subagent brief you write quotes this block verbatim.
