# G1-2 affine continuous joint-refinement interface evidence (2026-09-24)

## Purpose and scope

`G1_2AffineContinuousJointRefinementInterface20260924.lean` is the minimal
project-specific consumer joining the concrete affine
`ContinuousFloorRefinedAnchoredSliceAllocation` to the generic
joint-refinement middleware.  It is deliberately conditional on a supplied
canonical family

```lean
canonical : ℕ → Set (NSRSAmbient 2)
```

and uses only explicit hypotheses that its members are Borel, pairwise
disjoint, and cover the image of the particular anchored tangent cell.

## Checked declarations

For an affine continuous anchored allocation `A`, it defines

```lean
affineJointCell A canonical i k =
  A.allocation.anchored.tangentCell i ∩
    actualZeroSlice ... center_i ⁻¹' canonical k.
```

The checked interface proves:

- `measurableSet_affineJointCell`: every cross-cell is Borel under canonical
  Borelness, using continuity retained by the actual affine producer;
- `iUnion_affineJointCell_eq_tangentCell`: for one fixed `i`, its cross-cells
  reassemble exactly to the original tangent cell under that explicit image
  coverage premise;
- `measure_iUnion_affineJointCell`: in the one fixed tangent-space measure,
  Borel pairwise-disjoint canonical cells give the exact countable measure
  reassembly of the covered portion;
- `measure_iUnion_affineJointCell_eq_measure_tangentCell`: adding explicit
  coverage identifies that sum with the original tangent-cell measure.

The last two results intentionally quantify a measure on **one fixed tangent
domain**.  The tangent spaces depend on `i`; this interface therefore does
not make an invalid global disjoint-union assertion across children.

## Boundary

This artifact does not supply `canonical`, its Borelness, its disjointness, or
its coverage premise.  In particular it proves neither canonical nonescape,
selected-source transport, an anchored-to-canonical bridge, canonical physical
cell identification, common-coordinate transport, nor an area/floor to
`sliceCharge` inequality.  It also does not turn the project area formula into
a charge statement.

## Replay

From repository root:

```sh
lake build Research.NoiseSelectedRectification.G1_2AffineContinuousJointRefinementInterface20260924
```

The focused replay passed on 2026-09-24.  The three `#print axioms` reports
contain only Lean's ordinary `propext`, `Classical.choice`, and `Quot.sound`.
