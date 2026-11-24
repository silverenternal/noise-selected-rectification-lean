# Affine C1-aligned determinant-bound blueprint (2026-09-24)

## Atomic objective

Produce a finite `H` bounding the determinant of the literal selected local
inverse at every exact frozen-Haar preimage used by the aligned live-density
consumer.  Preserve the allocation, anchored centre, inverse, derivative
equivalence, COV data, measures, and canonical child `(0,0)`.

## Semantic boundary

The existing `Q.P.cell` is open.  Containment of its chart image in an open
C1 ball does not by itself bound a continuous derivative near the boundary.
Therefore shrink the same affine square radius by one half.  The closed
half-radius coordinate square lies strictly in the old open square and is
compact.

## Proof skeleton

1. Rebuild the aligned cell at half radius by monotonicity, restricting the
   same-cross-image certificate with the existing typed middleware.
2. Retain the same inverse agreement/C1 ball in a refined `Q'`.
3. Parametrize a compact ambient preimage envelope by the closed affine
   coordinate square, the literal global inverse, selected chart, and exact
   derivative equivalence.
4. Use C1 regularity on the old cell to prove continuity of the absolute
   determinant on this compact envelope.
5. Extract a real bound, convert it to finite `ENNReal`, and use exact
   rectangular mixing plus canonical/Euclidean coordinate identification to
   place every requested product preimage in that envelope.

## Failure gate

Do not claim a bound for an arbitrary unshrunk open cell.  Do not replace the
selected inverse by the global affine inverse or the live density by a raw
seed.  The output must quantify over the literal `alignedNormalWindow` times
the literal base footprint of the refined exact cell.

## Acceptance

Focused Lean replay passes without `sorry` or `admit`, the produced `H` is
proved unequal to `∞`, and printed axioms remain within the project standard
boundary.
