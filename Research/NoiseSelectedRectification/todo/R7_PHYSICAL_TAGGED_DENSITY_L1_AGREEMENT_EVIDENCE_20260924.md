# R7 physical/tagged density half-`L1` agreement (2026-09-24)

**Status: verified (Lean), scoped coordinate-interface closure.**

## Exact atom

[`R7PhysicalTaggedDensityL1Agreement20260924.lean`](../R7PhysicalTaggedDensityL1Agreement20260924.lean)
composes the two independently formalized density partitions.  Given positive
literal selected-head raw mass, it proves

\[
 {\tt physicalDensityTV}_{\rm physical}(p,q)
 = {\tt physicalDensityTV}_{\rm tagged}(D.{\tt toReal},Q.{\tt toReal}).
\]

Both sides have already been shown to equal the same literal physical omitted
posterior mass.  At critical successor roots, the new atom additionally
records their equality and the common value

\[
  {\tt criticalPostRootTailMass}(n+1,T) /
  {\tt scalarEquation49K}(n+1,1/2).
\]

## What this closes

It removes any remaining ambiguity between the already-proved **literal
physical** common-reference density calculation and the already-proved
**tagged natural-reference** real-density calculation for this exact
posterior/candidate pair.  The proof is deliberately through their common
omitted-mass identity, so it needs no invented inverse of the many-to-one
square/sign map and no unproved Radon--Nikodym reconstruction.

## Deliberate boundary

`physicalDensityTV` remains the repository-defined half real-density `L1`
expression, separately parameterized by its reference measure.  This atom
makes no claim about:

- `SignedMeasure.totalVariation` or a supremum over measurable events;
- equality with the manuscript's coordinate-TV convention;
- a reverse tagged-to-physical pushforward or weighted pullback; or
- a general coordinate-map instance of
  `R7PhysicalCoordinateL1MapTransport20260923`.

Those statements need their own common-reference/Jordan or weighted
change-of-variables theorems.

## Focused replay

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7PhysicalTaggedDensityL1Agreement20260924.lean
```

Outcome: exit `0`.  Both printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`.

## Registered replay

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.  On the current worktree:

```text
lake build FlowAArchitectureProofs
  exit 0; 9,756 jobs
lake env lean scripts/NSRTrustedBoundary.lean
  exit 0; 14,002 VPSP declarations
bash scripts/check_nsr_trusted_boundary.sh
  exit 0; no sorry/custom axiom/opaque source
```

`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_physical_tagged_l1_agreement.json`
records 532 cited / 1,106 local / 0 missing / 0 uncovered, SHA-256
`1c60978145fba34cb2de7949879b90b2d774b06f4b4581cf8a3dbfb2725c0260`.
