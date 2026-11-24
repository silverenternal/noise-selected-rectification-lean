# N1 affine weighted physical intrinsic reassembly semantic audit (2026-09-24)

## Status

`passed_scoped`; registered, with direct target and full-tree replay passed.

No direct focused command for this module is recorded in this lane.  The
module remains conditional middleware regardless of replay status because
its tangent-envelope-to-coefficient premise is not supplied by the affine
floor theorem.

## Literal alignment

- Physical centre: the same `qPhysical` occurs in the cell and physical weight.
- Normal window: every cell uses `affineUniformNormalWindow R`.
- Encoding: the base family uses `Nat.unpair`; a pair owner uses the matching
  `Nat.pair p.1 p.2`.
- Tangent owner: unfolding gives the existing
  `pairDisjointifiedTangentBase ... p` exactly.
- Cross-image: the weighted bound charges `affineJointImage ... p` with the
  same pair `p`.
- Measure: physical integrals use ambient `volume`; coordinate integrals use
  `(volume : Measure real).prod volume`; tangent integrals use real `volume`.

## Mathematical audit

The local estimate keeps the genuine decaying tangent Gaussian.  Its common
normal constant is the full-axis integral of the matching normal Gaussian,
already proved finite.  Restricting that factor to the radius-`R` window can
only decrease it.

The coefficient conversion uses pointwise domination before integration.  It
does not multiply unweighted base volume by a coefficient below one.  The
existing continuous-floor lower bound is used only by the intrinsic
reassembly theorem and is not reversed.

## Remaining premise

To instantiate the final theorem with a chosen floor coefficient, prove on
each exact owned tangent base

```text
affineSeparableTangentEnvelope t <= c p.1.
```

No current lower-floor theorem supplies this upper-envelope statement.
