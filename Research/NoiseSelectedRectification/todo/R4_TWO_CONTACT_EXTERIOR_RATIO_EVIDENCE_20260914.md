# R4 Exterior-to-Quartic Ratio Evidence

Implemented in `P2TwoContactExteriorRatio.lean`.

The formal theorem
`VPSP.P2TwoContactExteriorRatio.tendsto_exteriorEvidence_div_quarticCutoffEvidence_zero`
states

```text
exteriorEvidence(epsilon) / quarticCutoffEvidence(epsilon) -> 0
```

along `epsilon -> 0+`.  The numerator is the literal complement of the two
closed cutoffs and the denominator is the literal `[2/3, 4/3]` cutoff under
the same normalized Gaussian density.

The analytic bridge
`tendsto_exterior_envelope_div_quartic_scale_zero` derives the fractional
`epsilon^(1/4)` estimate from the trusted integer-power Gaussian energy-gap
tail.  Both printed theorem audits contain only the permitted Lean logical
boundary (`propext`, `Classical.choice`, `Quot.sound`).

This evidence discharges the exterior-ratio input to the existing abstract
three-region interface only.  A final selection result still requires a
similarly weighted quadratic-cutoff upper bound and a verified decomposition.
