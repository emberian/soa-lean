# Lane K (Kraft–Chaitin, coding theorem): notes

Files: `SOA/Solomonoff/KraftChaitin.lean` (645 lines), `SOA/Solomonoff/Coding.lean` (499 lines).
Both `lake build SOA.Solomonoff.KraftChaitin` / `SOA.Solomonoff.Coding` green, no warnings;
curated linters (flexible, multiGoal, longLine, cdot, lambdaSyntax, refine, unusedSectionVars,
docPrime, show, missingEnd, unusedVariables) clean. `linter.all` not used: it switches on the
`tacticAnalysis.tryAtEachStep*` linters, which run grind/aesop at every tactic step (minutes,
thousands of lines of noise). Logs in `lanes/kraftchaitin-logs/`.

## KraftChaitin.lean
- Allocator: free list `F : List (List Bool)`, strictly decreasing lengths (`Sorted`) and
  pairwise incomparable (`Antichain`). `step F (some ℓ)`: `σ` = head of
  `F.dropWhile (ℓ < |·|)` (the longest free word of length ≤ ℓ), answer `σ0^{ℓ-|σ|}`, replace
  `σ` in place by `split σ (ℓ-|σ|)` = `σ0^{m-1}1, …, σ1`. `free r n`, `code r n` iterate it over
  a request stream `r : ℕ → Option ℕ` (`none` = no request at this stage).
- Why sortedness: distinct lengths give `Sorted.weight_lt` (all free words longer than ℓ ⇒ free
  weight < 2^{-ℓ}), which is the whole "request fits ⇒ served" argument; keeping the list sorted
  makes "longest free word of length ≤ ℓ" a `dropWhile`, which is primitive recursive with
  Mathlib's `list_findIdx`/`take`/`drop`.
- Prefix-freeness holds for every request stream (no Kraft hypothesis): `eq_of_code_prefix`.
- Exact characterisation: `isSome_code_iff` (served iff `2^{-ℓ} ≤ weight (free r n)`),
  `weight_free_add_sum` (free + served = 1).
- Computability: `primrec_step`, `computable_free`, `computable_code`.
- Machine: `PrefixMachine.ofRequests r hr` for `r : ℕ → Option (ℕ × α)` computable; run is
  `Nat.rfindOpt` over stages; `mem_run_ofRequests`, `exists_program_ofRequests`,
  `KP_ofRequests_le`.
- Instances: `decide` runs the allocator on `2,1,-,3,3` and on an over-request; lengths `i+1`;
  machine for requests `(n+1, n)`.
- Mathlib: `InformationTheory.IsPrefixFree` reused (`isPrefixFree_range_code`,
  `PrefixMachine.prefixFree`). Mathlib's Kraft.lean has only the inequality (offline, over ℝ),
  no converse and nothing online.

## Coding.lean
- `Coding.requests q`: stage `⟨a, k, s⟩` (Nat.unpair twice), `x = decode₂ a`, request
  `(k+1, x)` iff `issued q x k s` (stage `s` is the first with `den < num * 2^k`, i.e.
  `2^{-k} < num/den`). `decode₂` (not `decode`) so each `x` has one code and weights are not
  double counted.
- `tsum_reqWeight_requests_le : ∑' n, reqWeight (lengths (requests q) n) ≤ ∑' x, μ x`.
- `PrefixMachine.ofSemimeasure hμ` (noncomputable only through `hμ.choose`).
- Constant is 2, and no universality is needed for `KP_ofSemimeasure_M_le_KU`.
- `Optimal` is defined as additive optimality over all `PrefixMachine α`; existence comes for
  free from the coding construction applied to a universal monotone machine plus the existing
  `Universal.KU_le_KP`. No universal prefix machine by simulation was built.

## Not done
- Lower semicomputability of `x ↦ twoPowNeg (V.KP x)` (the other half of "2^{-K} is a universal
  lower semicomputable discrete semimeasure"). Kraft for `KP` is there
  (`tsum_twoPowNeg_KP_le_one`); what is missing is an enumeration of `V`'s halting programs
  phrased as `LowerSemicomputable`.
- Coding theorem for words (`Km U h` against `M U h` for `|h| > 1`): false in general for
  monotone complexity (Gács' gap), not attempted.
- Pairing / conditional prefix complexity, now unblocked since prefix programs are
  self-delimiting.

## For the root (existing files I did not touch)
- `Complexity.lean` module docstring still says the converse bound "is not proved here".
- `STATEMENTS.md`, `README.md`, `SOA.lean` do not mention/import the two new modules.
- `SOA/ContentAddressed.lean` has `twoPowNeg_add_nat` (in `SOA.ContentAddressed`); Coding.lean
  has `SOA.Solomonoff.twoPowNeg_add_natCast` with the factors in the other order. One of them
  should move next to `twoPowNeg` in Complexity.lean.
- Source attributions in the two module docstrings are from memory and say so.
