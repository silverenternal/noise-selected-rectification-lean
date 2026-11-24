# G2-1 common-rank zero-fibre area assembly evidence (2026-09-18)

## Checked artifact

`P2NSRSCountableCommonRankZeroFibreAreaAssembly.lean` elaborates with

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCountableCommonRankZeroFibreAreaAssembly.lean
```

and reports only the standard kernel axioms (`propext`, `Classical.choice`,
`Quot.sound`); it contains no `sorryAx`.

## Result

`exists_countable_commonNormalRank_zeroFibre_area_assembly` combines the
common NSR-S normal-rank dimension bridge with countable variable-chart
Hausdorff/normal-Gram assembly. Its geometric premise is the weakest exact
one currently available:

```text
allocatedPiece i ∩ zeroFibre
  = actualZeroSlice (x i) '' tangentCell i.
```

The proof rewrites each canonical physical base by the checked identity
`canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction`
and then applies the common-normal-rank assembly. Thus normal ranks may vary
across charts only through a common value `q`; the tangent kernels need not be
the same subspace.

## Scope and remaining gap

This is a conditional G2-1 bridge, not a general NSR-S coarea theorem. The
zero-fibre image premise, measurability of the tangent cells, and local
small-ball containment remain explicit. Current allocation hypotheses do not
derive these image identities, so G2-1 remains `in_progress`.
