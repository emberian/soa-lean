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

# Round 2: universal semimeasure, conditional complexity, symmetry of information

New files (all green, curated linters clean, axioms = propext/Classical.choice/Quot.sound):
`SOA/Solomonoff/TwoPowNeg.lean`, `DiscreteSemimeasure.lean`, `ConditionalComplexity.lean`,
`SymmetryOfInformation.lean`. Build: `lake build SOA.Solomonoff.SymmetryOfInformation`.

## DiscreteSemimeasure.lean
- `stageEval hf s a` for any `Partrec f`: step-bounded evaluation with sound / complete / mono /
  primrec lemmas. Every later construction uses it instead of raw `Code.evaln`.
- `LowerSemicomputable.of_iSup` (running maximum of rationals, `runMax`).
- `PrefixMachine.lowerSemicomputable_twoPowNeg_KP` (every prefix machine, not only optimal).
- `IsUniversalSemimeasure`; `Optimal.isUniversalSemimeasure`;
  `Universal.isUniversalSemimeasure_M_singleton`.
- `PrefixMachine.tsum_programs_le_M` (from `tapeMeasure_exists_prefix_mem` in Measure.lean) and
  `Optimal.tsum_programs_le`: the sum form of the coding theorem. This is what the hard direction
  of symmetry of information needs.

## ConditionalComplexity.lean
- `CondPrefixMachine γ β`, `K`, `Optimal`.
- Universal machine by *trimming*: program `0ⁿ1q` runs code `n` on `(z, q)`; `q` is accepted at a
  stage where it has halted and no comparable word has (`Trim.clash` checks all words with
  `encode q' < s`; `Code.evaln_bound` makes that enough). Prefix-free for every code, identity on
  codes that are already prefix-free. `universal_optimal`.
- `CondPrefixMachine.ofRequests`, `K_ofRequests_le`: Kraft–Chaitin uniformly in the condition
  (`computable₂_free`, `computable₂_code`). KraftChaitin.lean's `computable_free/code` are the
  constant-parameter case and could be derived from these.
- `Optimal.K_le_KP`, `K_lt_top`, `K_self_le`; `PrefixMachine.exists_lt_KP`.

## SymmetryOfInformation.lean
- Easy: `PrefixMachine.pairWith` (stage machine; split point found with `Nat.findGreatest`),
  `Optimal.KP_pair_le` (condition `(x, p)`, any program `p` of `x`), `KP_pair_le_length`.
- Hard: `SymmetryOfInformation.requests`, `tsum_reqWeight_requests_le`,
  `Optimal.exists_condPrefixMachine`. Works because the allocator refuses overflowing requests,
  so the machine is prefix-free also under wrong guesses `k ≠ K(x)`.
- `symmetry_of_information`.

## Dedupe of `twoPowNeg (k + c)`
Canonical: `SOA.Solomonoff.twoPowNeg_add (a b : ℕ∞)` in TwoPowNeg.lean (imports only Complexity).
Call sites to switch (not edited by me):
- `SOA/ContentAddressed.lean`: definition `twoPowNeg_add_nat` (line ~1037) and its uses
  (`rw [testWeight, testWeight, ← twoPowNeg_add_nat]`, line ~1052, and any later ones);
  replacement: `twoPowNeg_add` + `twoPowNeg_coe` + `mul_comm`.
- `SOA/Solomonoff/Coding.lean`: definition `twoPowNeg_add_natCast` and its one use in
  `PrefixMachine.Optimal.le_twoPowNeg_KP`; replacement: `twoPowNeg_add` + `twoPowNeg_coe`.
TwoPowNeg.lean ends with an `example` deriving the ContentAddressed form.

## Not done
- `K(y | x*)` vs `K(y | x, K(x))` equivalence as a stated theorem (the easy direction is proved
  for the condition `(x, p)` with `p` any program, which covers `x*`).
- Chain rule variants with logarithmic terms for plain conditions `K(y | x)`; conditional coding
  theorem; mutual information.

# Round 3: audit fidelity items

## 1. Km vs textbook Km: `SOA/Solomonoff/KmStandard.lean` (done)
- `describes_iff_exists_length`: compactness, via `IsCompact.elim_directed_cover` on the closed
  cylinder of `q` in Cantor space (`isOpen_setOf_take_mem`, `isClosed_setOf_take_mem`).
- `rePred_describes`: `Describes U` is r.e. (Mathlib `REPred`), by searching for the bound `N`.
- `StdMonoMachine`: r.e. relation `rel p h`, monotone in `p`, prefix-closed and consistent in `h`.
  `MonoMachine.toStd` (rel := `Describes U`, `Km` equal by `rfl`), `StdMonoMachine.toMono`
  (longest output enumerated within `|w|` steps on a prefix of `w`), `Km_toMono_le`.
- `Universal.optimal_toStd`, `Universal.Km_le_and_le`.
- Only `Km R.toMono ≤ R.Km` is proved for `toMono`, not equality: `Describes R.toMono p h` can
  hold because both one-bit extensions of `p` give `h` while `R` itself needs the extra bit.
  Equality is not needed for the O(1) equivalence.

## 2. Zero denominators: `SOA/Solomonoff/SemicomputableStandard.lean` (done)
`lowerSemicomputable_iff_standard` holds for every `f : β → ℝ≥0∞`, no finiteness hypothesis:
`(0,0)` stages become `0/1`, `(a,0)` stages become `a*n/1` (the value is `⊤` and stays `⊤`),
then `runMax` restores monotonicity.

## 3. Levin for a finite alphabet: NOT done
Not a mathematical obstruction. The construction in `Levin.lean` (tables of input words owning
output words, `inherit`, `promote` from the parent `x.dropLast`) does not depend on the output
alphabet. What is binary-specific is the counting layer: the three-way partition of owners of an
extension of `y` into "exactly `y`", "extends `y0`", "extends `y1`" (lemmas around lines 220-260,
`cnt_eq_free_add` 496, `target_le_or_cnt_eq` 555) and `le_M_levinMachine_append` (687-740) with
its sibling `!b`. For a finite alphabet these become `free y + ∑ a, cnt (y ++ [a])` and
`∑ a, ν (y ++ [a]) ≤ M y ⟹ ν (y ++ [b]) ≤ M (y ++ [b])` (same argument: the parent's free words
are `M y - ∑ a, M (y ++ [a]) ≥ ν (y ++ [b]) - M (y ++ [b])` because `M (y ++ [a]) ≤ ν (y ++ [a])`
for every `a`). `req` must enumerate `List α` (use `decode`), entries become `List Bool × List α`.
That is a port of most of an 829-line file owned by lane H; lane K stopped here for context
budget. A reduction to the binary theorem (encode letters as bit blocks) is possible but needs
closure of `LowerSemicomputable` under finite sums and a block codec, and is not shorter.
