# G2-2 affine actual-tangent Jacobian semantic audit (2026-09-24)

## Object identity

The proved map is exactly

```text
actualTangentMap affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility x p
```

whose definition is

```text
fderiv localInverse (WithLp.toLp 2 p) ∘ euclideanProductInr.
```

The comparison map is the `subtypeL` of the same kernel

```text
(fderiv ℝ (derivativeRangeResidual affineSheetPlaneForward x) x).ker.
```

There is no change of centre, tangent type, product norm, or physical
codomain.  The proof never invokes the separate theorem computing the Gram
factor of `rankSelectedNormalRestriction`.

## Domain audit

`exists_affineSheet_actualTangent_normalGram_eq_one_on_closedBall` starts from
the owned Euclidean local-inverse differential ball.  For
`t ∈ closedBall p0.snd (R/2)`, it proves literally

```text
WithLp.toLp 2 (p0.fst,t) ∈ ball p0 R
```

using the `WithLp 2` norm of a pure second-coordinate displacement.  Thus the
left-inverse differential used by the proof holds at the exact point passed
to `actualTangentMap`.

## Measure and area audit

The unconditional area theorem retains:

* source measure: `volume` on the derivative-kernel subtype;
* target measure: ambient `euclideanHausdorffMeasure 1` on `Plane`;
* map: the same `actualZeroSlice ... x`;
* cell: an arbitrary measurable subset of the returned closed tangent ball.

It intersects the Jacobian radius and the previously certified area radius.
It does not assert an allocation footprint lies in that ball; that separate
retained-radius handoff remains a downstream obligation.

## Status

The exact unit actual-tangent Jacobian and unconditional local area producer
are `passed`.  Instantiating an allocation-level
`AffineSameCrossImageAreaCertificate` still requires proving that its exact
base footprint lies in this returned ball and retaining the same centre and
child indices.

