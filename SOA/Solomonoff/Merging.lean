import SOA.Solomonoff.Merging.Density
import SOA.Solomonoff.Merging.BlackwellDubins
import SOA.Solomonoff.Merging.Semimeasure
import SOA.Solomonoff.Merging.Muller

/-!
# Merging of opinions and multi-step prediction

The convergence theorem of `SOA.Solomonoff.Convergence` and its almost-sure form in
`SOA.Solomonoff.Muller.AlmostSure` concern the prediction of the *next bit* along the realised
sequence. The files imported here extend this to predictions about the whole future.

* `SOA.Solomonoff.Merging.Density`: the filtration of the first `n` bits; conditional
  expectation is a cylinder average; Lévy's upward theorem on the Cantor space
  (`ae_tendsto_cylAverage`).
* `SOA.Solomonoff.Merging.BlackwellDubins`: merging of opinions for binary sequences. If
  `P ≪ Q`, the conditional distributions given the first `n` bits merge in total variation,
  `P`-almost surely (`ae_tendsto_condVariation`); the hypothesis cannot be dropped
  (`not_ae_tendsto_condVariation_dirac`).
* `SOA.Solomonoff.Merging.Semimeasure`: a semimeasure that dominates a measure predicts the
  next `k` bits as the measure does, asymptotically and uniformly in `k` (`ae_mergesAlong`), and
  asymptotically leaks no mass over any horizon (`ae_tendsto_measurePart_div`).
* `SOA.Solomonoff.Merging.Muller`: Müller's Lemma 4.3 and Theorems 4.4 and 5.2 (*Law without
  law*, Quantum 4, 301 (2020)) for continuations of every length, for a universal `M`, for the
  algorithmic prior, and for every lower semicomputable measure.

Not proved here: a rate. The one-step theorem bounds the summed expected squared errors by
`log (1/c) / 2`; the analogous bound for `k`-step predictions (by a block chain rule for the
relative entropy and Pinsker's inequality on `2^k` outcomes) is not formalised.
-/
