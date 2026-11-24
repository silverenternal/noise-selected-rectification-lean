# G1-2 derived physical base and compact-head geometry

Date: 2026-09-15

Status: **passed local geometric atoms; G1-2 and G2-2 remain `in_progress`.**

`P2NSRSPhysicalBaseIncidence.lean` derives the part of the intended owner
interface that follows from the present clean/ownership API.  For a Borel
ambient subcell of one certified canonical COV source it proves that its
literal target-fibre portion is Borel, its frozen zero-normal tangent
footprint is Borel, and footprint membership is equivalent to a realized
literal physical-base point with the exact chart coordinate.

`P2NSRSFiniteHeadLocalCOVGeometry.lean` derives, for every compact
`K subset zeroFibre`, a finite canonical-source head covering `K`, one
positive common physical COV radius and determinant lower bound, and an
exact promoted-allocation head/tail reassembly.  These constants are finite
infima of actual reciprocal-grid certificates, not added hypotheses.

Neither theorem controls a nonzero normal section.  Fubini for the Borel
coordinate subcell is already available, but the zero-normal slice is null
in positive normal dimension and supplies no almost-everywhere section bound.
Thus the remaining theorem is still to derive, for actual refined ambient
pieces, a source-valid normal-window/base-footprint containment plus the
ambient-volume-to-base-charge estimate.  The generic countermodels remain
outside the new compact-core conclusions and continue to rule out obtaining
that statement from allocation Borelness alone.

Verification:

```sh
lake build Research.NoiseSelectedRectification.P2NSRSPhysicalBaseIncidence \
  Research.NoiseSelectedRectification.P2NSRSFiniteHeadLocalCOVGeometry
lake env lean scripts/NSRTrustedBoundary.lean
```

The exported declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.
