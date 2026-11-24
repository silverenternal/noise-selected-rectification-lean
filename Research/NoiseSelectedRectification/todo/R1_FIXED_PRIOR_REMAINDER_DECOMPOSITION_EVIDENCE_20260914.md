# R1-S actual remainder decomposition evidence

`R1FixedPriorRemainderDecomposition.lean` proves the real measure identity

```text
rawEvidence(n) = baselineEvidence(n) + tsum_k atomEvidence(n,k).
```

The proof uses `integral_add_measure` for the actual prior numerator and
`integral_sum_dirac_eq_tsum` for its countable Dirac component.  It proves
the atomic series is summable by the already checked fixed weight summability,
with `0 <= atomEvidence(n,k) <= spikeWeight(k)` for every index.  It also
proves the exact selected identity `atomEvidence(n,n)=selectedMass(n)`.

It additionally proves the continuous baseline bound by the exact full-line
Gaussian mass:
`baselineEvidence(n) <= sqrt(pi / (1 / (2 * noiseLevel(n)^2)))`.
The module then proves this full Gaussian mass is at most `2 exp(-s_n)`, and
therefore establishes the candidate baseline term
`baselineEvidence(n) <= 2 exp(-s_n)`. The proof uses `pi <= s_n`, derived
from `pi < 4 <= s_n`, and exact square identities for the exponential and
square-root factors.

For the later atomic part, the module now proves
`atomEvidence(n,n+1) <= exp(-2*s_n)`: likelihood is at most one and the
successor fixed weight is exactly `exp(-2*s_n)`. This validates the first
tail scale without yet claiming a bound for the full reindexed tail tsum.

It now additionally proves for every `j` the pointwise tail envelope
`atomEvidence(n,n+1+j) <= exp(-2*s_n) * exp(-j)`. Thus the remaining full
tail estimate has been reduced to a standard summable geometric comparison
and a tail-reindexing identity; no probabilistic or measure premise remains.

This closes the measure-theoretic decomposition edge identified in the
previous R1-S evidence.  It does not yet prove the numerical baseline,
earlier-index, and later-index bounds required for
`rawEvidence <= selectedMass + competingMassUpper`; those estimates are now
isolated as genuine scalar/series goals over this checked identity.
