# G1-2 single-charge transport obstruction

Date: 2026-09-15

Status: **kernel-checked route obstruction.**

`P2LeastIndexSingleChargeTransportObstruction.lean` strengthens the earlier
empty-own-slice countermodel.  In the finite least-index model, there do not
exist disjoint tangent base sets `B0`, `B1` that product-saturate both the
first cell `U0` and later allocated cell `D1`.  The points `(0,0)` and
`(0,3/2)` force the same tangent coordinate `0` into both bases.

Therefore even a cross-cell reassignment cannot derive a disjoint,
single-charge product-saturated owner family from least-index allocation
alone.  A valid G1-2 successor must use additional geometric structure or a
different physical tail mechanism; it may not claim that allocation
bookkeeping constructs the required charge transport.

```sh
lake build Research.NoiseSelectedRectification.P2LeastIndexSingleChargeTransportObstruction
lake env lean scripts/NSRTrustedBoundary.lean
```
