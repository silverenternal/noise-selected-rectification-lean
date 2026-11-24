# G1-2 periodic sheet chart-compatible product bridge

Date: 2026-09-15

Status: **kernel-checked local NSR-S geometry.**

`P2NSRSPeriodicSheetChartCompatibleProduct.lean` proves that every periodic
sheet point has an actual Euclidean rank-selected chart ball inside the chart
target.  On that ball its metric local inverse equals the physical chart
inverse, and zero normal coordinate is equivalent to literal sheet-stratum
membership.  The second theorem gives the same domain as an explicit
normal-ball times tangent-ball region before `WithLp` transport.

This connects the periodic witness to the actual local NSR-S chart API.  It
does not identify the global swap coordinate with that chart, prove global
allocation saturation, or supply a global single-charge budget; G1-2/G2-2
remain in progress.

```sh
lake build Research.NoiseSelectedRectification.P2NSRSPeriodicSheetChartCompatibleProduct
lake env lean scripts/NSRTrustedBoundary.lean
```
