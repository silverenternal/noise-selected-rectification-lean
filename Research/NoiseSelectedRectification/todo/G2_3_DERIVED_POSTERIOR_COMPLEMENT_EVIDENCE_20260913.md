# Derived actual posterior complement and residual concentration

`P2NSRSDerivedPosteriorComplement.lean` contains five checked theorems:

- `tendsto_gapRegion_mass_div_fullEvidence_zero`: the actual normalized
  likelihood ratio tends to zero on any measurable region with a fixed
  positive residual-energy gap. Its polynomial evidence floor is derived
  from `exists_minimumRank_fullEvidence_floor`; it is not a hypothesis.
- `tendsto_complement_mass_div_fullEvidence_zero`: applies that result to
  the unchanged near-level canonical allocation complement using the
  already-derived nonescape residual barrier.
- `tendsto_residualPosteriorMeasure_complement_toReal_zero`: obtains the
  conclusion directly for the real mass assigned by the existing actual
  normalized residual posterior measure to that same complement.
- `tendsto_normalized_test_complement_zero`: the normalized contribution
  of any bounded measurable scalar observable on that complement tends to
  zero. It uses the same region and full evidence denominator; integrability
  follows from measurable bounded test times the actual integrable likelihood.
- `tendsto_residualPosteriorMeasure_residual_ge_toReal_zero`: for every
  fixed δ > 0, the actual posterior mass of `norm residual ≥ δ` tends to
  zero. This last result needs no near-level nonescape assumption, because
  its energy gap δ² is explicit.

The common inputs are a nonempty clean fibre, local stratum ownership, a
Gaussian-compatible probability prior, and the original forward-map
regularity. Nonescape is used only for the canonical complement theorems.
No new floor, numerator limit, per-cell budget, or posterior identification
premise is introduced.

The old promoted-complement conditional interface requests a polynomial
floor for **every** positive epsilon. A positive-rank polynomial floor need
not hold at arbitrarily large noise under a probability prior. This module
instead uses the existing
`energyGapPosteriorRegionWeight_tendsto_zero_of_eventual_evidence` theorem
with the actual derived positive-noise window. It does not strengthen the
floor or change any predecessor's assumptions.

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSDerivedPosteriorComplement.lean \
  -o /tmp/P2NSRSDerivedPosteriorComplement.olean
```

Exit 0, no warnings. The log
`todo/G2_3_DERIVED_POSTERIOR_COMPLEMENT_CHECK_20260913.log` prints exactly
`propext`, `Classical.choice`, `Quot.sound` for all five theorems.

These results close normalized mass and bounded-test suppression outside
the existing canonical region and establish residual concentration. They do
not control the infinite allocation tail inside that region, prove tightness,
identify a weak limit, or show distance to the fibre converges to zero.
The remaining G2 global selection obligations therefore stay open.
