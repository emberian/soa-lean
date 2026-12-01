# Fable audit of held modules (2026-11-30): required corrections

Check files: /private/tmp/claude-501/-Users-ember-dev-armstrong-soa/e31f4c22-b038-4b90-8e6a-f76eff75be53/scratchpad/fable-audit/held/
(InfiniteCheck.lean, UdassaCheck.lean, SimCheck.lean, DsiaCheck.lean, DutchGenCheck.lean)

## SOA/DutchBooksGeneral.lean: commit with docstring corrections
- The ⇐ direction of `exists_dutchBook_iff` (any accepted bet with negative thirder value completes to a book) is the lane's addition; Briggs proves immunity plus two specific books. Do not call the iff "Briggs's immunity theorem".
- State that `cr` must be the agent's actual Sunday credence (fed the slot theory's 1/3 Sunday credence with the same credence at awakenings, the agent is bookable; the immune causal credence is then 1/5).
- State that the wallet is one agent's (correct for Hitchcock's and Briggs's single Beauty; no SOA/incubator claim).

## SOA/DSIA.lean: commit with docstring corrections
- Drop "is a martingale". State `E_q[D] = 1` with D = early-anchor weight / late-anchor weight (Armstrong's footnote verbatim).
- Delaying the anchor multiplies by 1/D, not D. On q = (1/2, 1/4, 1/4): E_q[1/D] = 9/8; the world's total weight is 8/3 (early) vs 3 (late). Record these numbers. (Possibly a slip in Armstrong's post III: "delaying the anchor doesn't change the expected weight on w".)

## SOA/Simulation.lean
- Trilemma and (#) sections: commit, but fix `bland_iff` wording. "Exactly α = β" holds only within the two-price family; a bridge with weights 1,3 (unsimulated) and 3,1 (simulated) also satisfies (#); the general condition is `simPost_eq_of_proportional`.
- Description-length section, corrections required:
  - remove "proposition (3) then gives no near-certainty of being simulated": for fixed k the credence s/(s+2^k r) still tends to 1 (s = 99·2^k·r gives 99/100);
  - `credence_dlBridge_le_half` only restates its hypothesis s ≤ 2^k r;
  - k : ℕ assumes simulated observers are dearer; if cheaper, the credence exceeds f_sim; the source does not fix the sign;
  - `credence_dlBridge_index` (1/(1+r)) charges an index to simulated observers only; charging the unsimulated too gives 1/2; a joint index gives f_sim. Label it asymmetric;
  - remove the Müller §6.2 attribution. Müller's point ("starting a computer simulation does not 'bring an observer into existence'"; the simulation algorithm is the best compression of the simulated states) concerns programs that output the stream without the host world, which the world × bridge × life factorisation excludes. A real comparison needs re-modelling (two program families for one stream mixed in P_L); say so.

## SOA/UDASSA.lean
- Definitions and `udassa_clock_eq`: commit with corrections ("constant" τ|h| varies with h; only the world posterior agrees; restricted to deterministic world-independent lives).
- "Where UDASSA and SOA differ" section: the results (`forgetful_udassa` vs `forgetful_soa`, `longevity_udassa` vs `longevity_soa`) are census-vs-address bridge choices, not theory differences (momentCensus on memoryless moments gives 1/2; prefix-coded time 3/5; momentAddress removes the longevity penalty). `forgetful_soa` uses one tails stream, inconsistent with SOA/Forgetful.lean's two streams. Restate these explicitly as census-vs-address facts with one hand-picked bridge per side, and say a real comparison needs the same bridge family on both sides.
- Finney machine docstring: the machine measure is the prefix kernel ("begins with"), which differs from `udassaJoint` in the clock case (`hpf` fails for clockContent; the machine-side longevity example gives 1/2, not 1/3). Finney's UD is exact output.

## SOA/Infinite.lean
- FNC / SIA / SSA / D-SIA sections: commit with corrections:
  - window dependence appears only for windows splitting galaxies (a ≠ b); any exhaustion by whole galaxies gives 1/3 (Armstrong's Question 1 vs 2);
  - `errorsQ_window` is a reparametrisation; Armstrong's density aggregation on the error-free world gives ε = 0 uniquely, so the [1/2, 2/3] range comes from non-density windows he excludes; drop "D-SIA cannot tell errors from a choice of aggregation";
  - FNC truncation-independence holds for the limit only: on (k, 2k) truncations the value is 1/(2+(1−ε)^k), ≈ 1/3 when εk ≪ 1 (Neal's regime); the limits ε → 0 and k → ∞ don't commute;
  - `matchProbE ε ⊤ = 1` is stipulated, including ε = 0; `fncPostE_top` has no ε ≠ 0 hypothesis: say so.
- SOA section (`tjoint_*`): retitle "complete per-world codes = census, by construction"; drop the claim that it confirms Stuart's §3.2. Note the counterexample: one shared prefix address code (2^-(o+1)) obeys Kraft and gives the infinite world 2/3 from a 1/2 prior.
