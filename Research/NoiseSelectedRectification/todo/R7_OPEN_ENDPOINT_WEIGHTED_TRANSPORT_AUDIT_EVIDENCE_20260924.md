# R7 open-endpoint weighted square-transport audit (2026-09-24)

## Blueprint

The remaining local R7 escape-window obligation restricts the actual square/sign
reference to the pullback of `Bool × Ioc 0 c`.  The preceding endpoint audit
proved that this pullback has an open left endpoint, while the older finite
branch theorem is stated only for `Icc a b` with `0 < a`.

This atom tests the narrower claim that the *endpoint itself* prevents
restriction or measurable-weight transport.  It must either construct the
literal open-endpoint weighted two-sign square transport from actual open
unweighted branch equalities, or identify a missing restriction API.  It must
not assert the separate logarithmic density equality required by
`R7PositiveWindowTransport.local_eq`.

## Checked atomic results

`R7OpenEndpointWeightedTransportAudit20260924.lean` proves:

- `source (Ioc 0 b) = source (Icc 0 b)` and the analogous negative-source
  identity.  The source already restricts to `Ioi 0` or `Iio 0`, so its square
  preimage has no source-point at zero.
- `target (Ioc 0 b) = target (Icc 0 b)`.  The target is a `withDensity` over
  Lebesgue measure and hence has `NullSingletonClass`; this uses
  `Measure.restrict_congr_set Ioc_ae_eq_Icc`.
- The corresponding three literal identities after `weightedSource`,
  `weightedSourceNeg`, or `weightedTarget`.
- Given actual unweighted open-window square pushforward equalities, the
  measurable-weight lift and its two-tag (`tagPos`, `tagNeg`) assembly.  The
  assembly is a theorem, using the existing checked `map_withDensity_comp`,
  and retains distinct sign weights.

The focused Lean check passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7OpenEndpointWeightedTransportAudit20260924.lean
```

The exported declarations report only `propext`, `Classical.choice`, and
`Quot.sound`.

## Semantic disposition

No actual open-endpoint weighted two-branch **escape-coordinate** CoV is
proved.  The two hypotheses of the lifting theorem are literal open-window
square-map equalities and are not constructed here.  More decisively, even a
completed square-map transport has target
`target (Ioc 0 b)`, whose reference is the square-Jacobian `withDensity`
measure; it is not the candidate `escapePositiveReference.withDensity
(escapeSquareLogDensity A)` on `Bool × Lebesgue`.

Thus the endpoint/restriction API is **closed as middleware**, while
`R7PositiveWindowTransport.local_eq`, `GlobalEscapeBaseCOV`, conventional TV,
and any `L1` convergence remain **blocked** on the distinct log-Jacobian
measure equality.  This file is neither an inhabitant of
`R7PositiveWindowTransport` nor a certificate wrapper disguised as one.

## Registered replay

The module was registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  A registered build completed 8,838 jobs.
A fresh trusted-boundary replay checked 14,305 `VPSP` declarations;
`bash scripts/check_nsr_trusted_boundary.sh` and `git diff --check` passed.
Coverage snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_open_endpoint_weighted.json`
records 536 cited sources / 1,133 import-closure sources / 0 missing / 0
uncovered.
