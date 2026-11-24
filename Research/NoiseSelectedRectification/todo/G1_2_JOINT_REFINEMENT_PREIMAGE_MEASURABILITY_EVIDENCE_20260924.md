# G1-2 joint-refinement tangent-preimage measurability evidence (2026-09-24)

## Scope

This note discharges the **conditional measure-theory step** in the proposed
anchored/canonical joint refinement.  It does not construct a canonical index,
an `AnchoredCanonicalSliceBridge`, a canonical charge transport, or a
nonescape certificate.

The checked Lean module is
`G1_2JointRefinementPreimageMeasurability20260924.lean`.

## Checked atom

For a Borel domain `s`, a map `f` continuous on `s`, and a Borel target `t`,
the module proves

```lean
MeasurableSet (s ∩ f ⁻¹' t)
```

in `measurableSet_inter_preimage_of_continuousOn`.  The proof restricts `f` to
the subtype `s`, uses continuity to obtain a measurable restricted map, takes
the Borel target preimage there, and transports it back with the measurable
subtype embedding.  Thus no global measurability of `f` is assumed.

It specializes this to every returned child of a
`FloorRefinedAnchoredSliceAllocation`:

```lean
MeasurableSet
  (A.anchored.tangentCell i ∩
    (actualZeroSlice data hclean (A.anchored.center i : _)) ⁻¹'
      canonicalPiece k)
```

provided the explicit premise

```lean
∀ i, ContinuousOn
  (actualZeroSlice data hclean (A.anchored.center i : _))
  (A.anchored.tangentCell i)
```

is supplied.  A second checked specialization takes `canonicalPiece k` to be
`nearLevelCanonicalAllocatedStratumSlice ... k`.  Its Borelness is already
provided by
`measurableSet_nearLevelCanonicalAllocatedStratumSlice`.

## Current boundary

The parameterized affine assembly exports only

```lean
A.anchored.tangent_measurable : ∀ i, MeasurableSet (A.anchored.tangentCell i)
```

and exact image equality.  It does **not** export a `ContinuousOn actualZeroSlice`
certificate on those returned tangent cells.  The local construction in
`G1_2AmbientBallRestrictedLocalActualSection20260921.lean` internally bounds
its selected cell by a closed tangent ball, but
`P2NSRSParameterizedCommonWindowAreaAssembly20260923.lean` retains only the
cell's measurability and image/area conclusions.  Its local radii and any
continuity certificate are not part of the returned API.

`G2_2ActualSliceTangentBallOccupancy20260923.lean` proves continuity only at
the tangent base.  That does not imply continuity on an arbitrary returned
allocation cell.  Therefore the new atom does not close the first
joint-refinement premise for the current affine allocation.

## Required re-entry API

A strengthened parameterized local assembly must retain, for each selected
child, either

1. `ContinuousOn actualZeroSlice (cell i)`, or
2. a closed tangent ball containing `cell i` together with a `ContinuousOn`
   certificate on that ball.

Then the checked canonical specialization supplies the required Borel
`T(i,k)` cells.  A later constructor must still establish their slice-image
equalities, reassembly, floor containment, and canonical indices; those are
separate obligations.

## Replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2JointRefinementPreimageMeasurability20260924.lean
```

The replay completed successfully.  The printed axiom reports contain only
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
