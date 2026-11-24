# N1 affine countable core physical-tube cover: static draft evidence

## Scope

This task belongs only to the second-stage N1/G2 programme.  QTDS and the
preceding JMAA submission are not dependencies and are not counted as
progress here.

Lean draft:

`Research/NoiseSelectedRectification/N1AffineCountableCorePhysicalTubeCover20260924.lean`

Status: **focused_replay_passed**.  Root repaired extension-name resolution,
added the exact coordinate-continuity import, and made the dependent empty/
nonempty branch explicitly classical.  `lake env lean` then passed with only
`propext`, `Classical.choice`, and `Quot.sound`; the module is registered.
The full serialized project replay remains pending for the current batch.

## Literal construction

For every point `x` of the exact set

```text
affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
```

the draft constructs `relativeInteriorCentreAtCorePoint x`.  Its centre is
literally `x`; its old row is literally `p.1`; and its relative-neighbourhood
certificate names the unchanged canonical child `p.2`.

The existing pair-localization producer is strengthened by
`exists_pairAlignedNormalTubeCell_with_relativeCentre`, which records the
equality between the output tube's stored centre and the input centre.  The
resulting physical candidate is the open global-coordinate square

```text
affineSquareAmbientPullback
  (affineSheetGlobalProductCoordinate centre) squareRadius
```

and `squareRadius > 0` follows from the stored common certified window.
The stored `AffineSameCrossImageAreaCertificate` still names `(0, p.2)`;
there is no substitution of child zero for `p.2`.

## Countable reduction

The point-indexed selected squares form an ambient open cover because each
literal centre lies in its own positive-radius square.  The affine plane is
second countable, hence hereditarily Lindelöf.  Applying
`IsLindelof.indexed_countable_subcover` produces
`AffinePairCountablePhysicalTubeCover`, a sequence for each nonempty pair
cross-image.  Each sequence entry retains:

- its `AffinePairAlignedNormalTubeCell`;
- centre membership in the same exact core cross-image;
- the positive square radius;
- the same-`p.2` local area-COV certificate.

Empty pair cross-images contribute the empty set.  The global candidate
index is

```text
AffineCoreTubeTripleIndex = (ℕ × ℕ) × ℕ
```

so its components are literally `(old row, canonical child, local number)`.
The draft proves

```text
⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  ⊆ ⋃ t : AffineCoreTubeTripleIndex, affineCoreTubeTripleCandidate t.
```

This is setwise coverage of the safe core cross-images.  Combined with the
registered boundary-null result, it can later be used as an almost-everywhere
cover for the intrinsic `H¹` interface.  It is not a setwise cover of the
boundary remainders.

## Exact remaining analytic boundary

The draft closes countable enumeration and local same-child **area COV**.
It does not assert unconditional live measure COV.

The concurrent static module

`N1AffineAllChildLiveMeasureCOV20260924.lean`

factors child-independent selected-coordinate COV data and gives an
all-child measure-level consumer conditional on

```text
HasAffineAllChildIntegralSubsetCOV P.toCOVData prior epsilon.
```

That premise is the earliest remaining analytic producer.  The older C1 and
inverse-COV proof chain is formulated for `AffineAlignedFirstNormalTubeCell`,
whose stored `areaCertificate` has type

```text
AffineSameCrossImageAreaCertificate ... 0 0.
```

Therefore the old child-zero theorem cannot be applied directly to the
triple family without a parameterized integral-subset COV proof on
`AffineAlignedNormalTubeCOVData`.  The present draft neither erases that
premise nor relabels a child-zero result as all-child.

## Root replay checklist

1. Replay `N1AffineCountableCorePhysicalTubeCover20260924.lean` after the
   all-child modules have stabilized.
2. Check the Lindelöf subtype elaboration and dependent proof irrelevance in
   `affineCoreTubeTripleCandidate`.
3. Print axioms for the three exported theorems and confirm only the standard
   trusted boundary.
4. Register the module only after focused replay and the full serialized
   project build pass.
