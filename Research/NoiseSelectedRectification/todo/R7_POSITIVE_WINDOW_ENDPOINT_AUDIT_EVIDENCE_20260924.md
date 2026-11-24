# R7 literal positive-window endpoint audit (2026-09-24)

## Status

**passed — a formal interface obstruction in the old finite transport route;
the literal local CoV remains blocked.**

## Atomic result

`R7PositiveWindowTransportEndpointAudit20260924.lean` proves, for `A > 0`
and `c > 0`, that on the actual positive square-coordinate branch,

\[
 (0,\infty)\cap \operatorname{escapeScalar}^{-1}((0,c])
 = (0,\exp(Ac)-1].
\]

It then proves that this set cannot equal any `Icc a b` with `0 < a ≤ b`.
The prior concrete finite branch transports require exactly those `Icc a b`
inputs.  Therefore neither old finite branch theorem can be applied directly
to even one literal escape window `Bool × Ioc 0 n` (`n ≥ 1`).

The restriction to the positive branch is material.  Lean's total real
`log` has values on negative arguments through its absolute-value extension;
the actual square coordinate is nonnegative, so the literal source route
must retain its positive-square support rather than identify an unrestricted
scalar preimage with the desired window.

## Mathlib API audit

Mathlib provides
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`, a genuine
change-of-variables theorem for a measure carrying the *derivative density of
the map itself*.  It does not directly discharge the needed transport of the
already weighted square measure
`volume.withDensity (1/(2 sqrt t))` to the candidate log density

\[
 \frac{A e^{Ay}}{2\sqrt{e^{Ay}-1}}.
\]

A literal `R7PositiveWindowTransport.local_eq` construction must therefore
supply a weighted-density transport argument (or an equivalent measure-ext
proof), compose it with both sign branches, and handle the open zero endpoint.
The old closed, separated finite-window results alone do not have the right
set argument.  This is not an impossibility claim for such a new proof.

No inhabitant of `R7PositiveWindowTransport` is constructed, and this audit
proves no global escape-reference formula, conventional TV identity, or
convergence claim.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/R7PositiveWindowTransportEndpointAudit20260924.lean
```

The two exported declarations report only `propext`, `Classical.choice`, and
`Quot.sound`.

The registered trusted-boundary replay checked 14,281 `VPSP` declarations and
`scripts/check_nsr_trusted_boundary.sh` passed.  Coverage snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_positive_window_endpoint.json`
records 536 cited / 1,130 import-closure / 0 missing / 0 uncovered,
SHA-256 `64f2d6490d3ccb6d18738244f280f7c55c33aacf9b4eebeb8908c798eae9f568`.
`git diff --check` passed.
