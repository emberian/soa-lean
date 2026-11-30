# Lane B (universal): notes

## Round 1: `exists_universal` (Universal.lean) -- done, audited by root.

## Round 2: prefix-free universal language + quality pass

### PrefixUniversal.lean (new)
- Negative: `IsProgramMachine.not_simulates_mapMachine`, `IsProgramMachine.not_universal`:
  no program-then-stream machine is universal in the frozen sense when α has two letters
  (it cannot simulate the copy machine: output depends on every tape bit, a program machine
  stops reading after its program). No prefix-freeness needed.
- Positive (right statement = universality within program machines):
  `progMachine W` (wait for W's first output, then feed W zeros) is a program machine over the
  prefix-free set `firstOutputs W` (`isProgramMachine_progMachine`, `isPrefixFree_firstOutputs`).
  `progMachine_simulates` transfers simulations of program machines T (given a pointwise lag
  `W.run (c ++ w) <+: T.run w` and `W.run c = []`, both true for universalMachine/header).
  `prefixUniversalMachine α := progMachine (universalMachine α)`;
  `prefixUniversalMachine_simulates` (every program machine T, any D_T, not even prefix-free),
  `M_prefixUniversalMachine` (M = Armstrong's P_L for L = prefixUniversalPrograms),
  `prefixUniversalMachine_dominates`, `prefixUniversalMachine_not_universal`.
- Key observation: any computable program machine T is equivalent to the program machine over the
  *decidable* set of minimal inputs where T first outputs; that is why no r.e./decidability
  hypothesis on D_T is needed.

### General.lean
- `dilutedBy`, `dilutedBy_tendsto_sia`: counts `a k + d w` (a → ∞, arbitrary measurable
  world offset d). `diluted_tendsto_sia` kept as corollary.
- Root suggested "n_k → ∞ uniformly" as condition: FALSE. `dilutedBy_proportional_not_sia`:
  counts k (heads) vs 2k+1 (tails), SSA answer is exactly (1+1/2)⁻¹ = 2/3 at every k, SIA 1/2.
  `dilutedBy_heads_only_not_sia`: bystanders only in heads worlds, limit 0.
- Instance binders made per-declaration (no `omit`), docstrings.

## Round 3: Complexity.lean (Kolmogorov complexity)
- Definition chosen: `Km U h` = shortest cylinder program (every tape beginning with q makes U's
  output begin with h); `KU U x := Km U [x]`. Works for any frozen-universal U (e.g.
  universalMachine), not the prefixUniversalMachine: programs of progMachine include clock bits,
  so their length is not |c| + |q|.
- Proved: Simulates.Km_le, Universal.Km_le / KU_le (invariance over all monotone machines),
  PrefixMachine (partial computable, prefix-free domain) + KP + toMono, Universal.KU_le_KP,
  Universal.Km_map_le / KU_map_le (computable f), twoPowNeg_Km_le_M (2^{-Km} ≤ M, const 1),
  tsum_twoPowNeg_KU_le_one (Kraft), Universal.Km_lt_top / KU_lt_top, exists_lt_KU (unbounded
  over infinite alphabets), PrefixMachine.pure + KP_pure instance.
- Not done: converse KP_univ ≤ KU + c; pairing/conditional K (cylinder programs are not
  self-delimiting, so concatenations cannot be parsed without the converse).

## Round 4: ProgramLDependence.lean + converse KP ≤ KU + c

- ProgramUniversal U := simulates every program-then-stream machine. Proved:
  prefixUniversalMachine_programUniversal, Simulates.programUniversal, switch_programUniversal,
  isProgramMachine_switch / isPrefixFree_switchPrograms / M_switch_eq_tsum (the switch of two
  program machines is a program machine over a prefix-free language, so its M is a P_L),
  programUniversal_cond_unconstrained (any program machine D over a prefix-free set, M D h ≠ 0),
  programUniversal_cond_tendsto_one (D = const [a, b]: P_L(b | a) → 1 for program-universal L),
  not_programUniversal_silent. Docstring section: the theorem holds for every D, so it says
  universality does not constrain one-shot predictions; nothing anthropic in particular.

### Converse `KP_univ ≤ KU + c`: not proved. Exact obstruction
1. `Describes U q [x]` IS r.e.: the set O_x = {ω | ∃ n, [x] <+: U.run (ω.take n)} is open and the
   cylinder [q] is compact, so [q] ⊆ O_x iff ∃ N, every length-N extension w of q has
   [x] <+: U.run w (monotonicity). Formalising needs König/compactness of Cantor space for this
   cylinder form (Mathlib has compactness of `ℕ → Bool`; the finite-depth extraction is work).
2. The O_x are pairwise disjoint (different first letters), so Σ_x λ(O_x) ≤ 1, and
   λ(O_x) ≥ 2^{-KU U x}. One cannot just enumerate describing q's as programs: their set is not
   prefix-free, and the minimal ones are not r.e. (minimality is Π1).
3. The standard route is the Kraft–Chaitin (KC) theorem: from an r.e. sequence of requests
   (k_i, x_i) with Σ 2^{-k_i} ≤ 1 build a prefix machine with a program of length k_i for x_i.
   Requests: for each k, issue (k + 1, x) once the enumerated lower approximation of λ(O_x)
   exceeds 2^{-k}. For fixed x the issued weights sum to at most 2^{-k₀} < λ(O_x) (k₀ the least
   issued k), so the total is < Σ λ(O_x) ≤ 1, and KP(x) ≤ KU U x + 2 + c. KC itself (online
   allocation of disjoint dyadic intervals, prefix-freeness and computability of the allocator) is
   not in Mathlib and is the real cost: several hundred lines. Also needed: lower-semicomputability
   of λ(O_x) uniformly in x (an r.e. union of cylinders), which lane Semicomputable may partly
   supply.
