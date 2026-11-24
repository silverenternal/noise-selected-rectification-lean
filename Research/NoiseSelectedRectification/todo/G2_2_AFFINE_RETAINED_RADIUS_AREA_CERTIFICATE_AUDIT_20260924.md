# G2-2 affine retained-radius area certificate semantic audit (2026-09-24)

## Retention audit

`ContinuousFloorRefinedAnchoredSliceAllocation` retains each centre, ambient
cell, tangent cell, measurability, image equality, density-floor domain, and
continuity of the actual slice.  It has no radius field.  The parameterized
producer used local coordinate bounds during construction but erased them
from its result.

`AffineAnchoredCertifiedAreaWindow A i` restores only the missing centre-local
area datum.  `exists_affineAnchoredCertifiedAreaWindow` works for every
existing `A` and `i`; it neither changes the allocation nor claims its tangent
cell lies in the returned ball.

## Literal-object audit

The containment theorem uses:

* the centre `A.allocation.anchored.center i` on every occurrence;
* the same physical `cell` in the footprint and selected-chart image;
* the exact `euclideanRankSelectedProductChart` and its `WithLp 2` target;
* the frozen raw coordinate `(p0.fst,t)`;
* source `volume`, ambient `H¹`, and the same `actualZeroSlice` map.

It does not substitute an ambient physical ball for a coordinate ball.  The
only metric step is the checked `WithLp.dist_snd_le` projection inequality.

## Certificate instantiation

`toSameCrossImageAreaCertificate` and its coordinate-image form construct the
existing certificate with unchanged `A`, `hnonescape`, `hne`, `cell`, `i`,
and `k`.  Therefore all downstream measured-map and charge consumers can use
the result without another transport layer.

## Exact remaining producer

The area-side dependency is now the single literal statement

```text
euclideanRankSelectedProductChart ... centre_i '' cell
  ⊆ closedBall p0 W.radius.
```

The existing selected-square anchored-window criterion only places this
image in an arbitrary retained inverse window.  No current field says that
window lies in the newly retained area ball.  Thus an unconditional
certificate for the already-built allocation remains `blocked` on this
same-object window/ball containment (in addition to whatever measurability
and same-child hypotheses its chosen `cell` still lacks).  The local area
and certificate-composition atoms themselves are `passed`.

