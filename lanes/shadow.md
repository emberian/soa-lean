# Lane F: anthropic shadow vs quantum immortality (SOA/Shadow.lean)

Status: green. `lake env lean SOA/Shadow.lean` clean; `lake build SOA.Shadow` ok. No sorry/axiom.
Axioms on all headline theorems: propext, Classical.choice, Quot.sound (lanes/shadow/axioms.log).

## Findings
- SOA (unnormalised): no immortality (`survNext_lt_one`), no shadow (`tendsto_survPost_zero`,
  `monotone_survPost`), forecast -> best allowed survival (`tendsto_survExp`).
- Per-world normalisation: exact shadow (`normPost_eq_prior`) + immortality (`sum_normCond`).
- Bridge: `post_eq_reweight` (SOA posterior = normalised posterior x surv^n, renormalised).
- Inside SOA: shadow iff risk constant & positive on support (`survPost_eq_prior_iff`);
  immortality iff risk 0 on support (`survExp_eq_one_iff`). Shadow does not imply immortality
  (`constRisk_shadow_not_immortal`).
- Global Solomonoff normalisation (Müller's P): immortality WITHOUT shadow
  (`globalCond_eq_sum`, `sum_globalCond`, `signal_three_predictions`: 7/16, 7/12, 1/2).
- Population: census over survivors = shadow; census over population / address bridge = update
  (`halfKilled_posteriors`: 1/2 vs 1/3, 1/3).
- Müller 2020 Obs 5.4 checked against source/muller/muller2020.txt: his P is the global
  Solomonoff normalisation (§3, lines ~635-645, 776), so his postulates = `globalCond`:
  immortality yes, shadow no. That corrects the coordinator's hypothesis (immortality + shadow).

## Not done
- Machine-level stretch (concrete MonoMachine in SOA/Solomonoff/): not attempted.
- linter.all: fixed field docstrings + module doc. Remaining: ppRoundtrip/minImports noise and
  6 optional "replace with grind" suggestions, left as is.
