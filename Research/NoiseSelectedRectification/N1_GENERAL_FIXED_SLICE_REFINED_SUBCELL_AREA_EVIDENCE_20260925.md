# General N1 refined-subcell area bridge (2026-09-25)

## Measurable-subcell transport

The theorem

```text
VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925.
  exists_actualZeroSlice_all_measurable_subcells_area_certificate
```

shrinks the literal compact actual-zero-slice certificate against the
existing all-subcells area radius.  On the resulting positive closed tangent
ball, every measurable subset inherits:

- continuity and injectivity of `actualZeroSlice`;
- strict differentiability and derivative injectivity at every point;
- literal stratum ownership; and
- the exact Hausdorff image formula with density
  `normalGramFactor (actualTangentMap ...)`.

The source ball itself is compact and Borel.  This is the requested transport
from the compact cell to arbitrary measurable refined tangent cells.

## Ownership-refined countable cover

The theorem

```text
VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925.
  exists_anchoredAllocation_refined_subcell_area_assembly
```

instantiates the bridge on an existing
`G1_2ZeroFibreAnchoredSliceAllocation20260923.ZeroFibreAnchoredSliceAllocation`.
That allocation already supplies:

- measurable ambient and tangent cells;
- pairwise-disjoint ambient cells;
- coverage of the literal zero fibre; and
- equality of every refined zero-fibre cell with its actual-slice image.

After assuming one common tangent dimension, the only additional premise is
that each returned tangent cell lies in its newly certified ball.  The theorem
then calls
`P2NSRSCountableTangentBallAreaReassembly20260921.
euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area` and
obtains the exact global Hausdorff-area sum.

## Earliest typed obstruction

The existing anchored allocation structure contains `tangent_measurable` and
`slice_image_eq`, but no tangent-ball radius or containment field.  Its
constructor proof internally obtains a bound named `hcellbound`; that bound is
discarded when the structure is built.  Consequently Lean cannot relate the
returned `A.tangentCell i` to the radius independently selected by the new
all-subcells certificate.

The precise missing declaration is now the single premise exposed by the
composition theorem:

```text
∀ i, A.tangentCell i ⊆ closedBall
  (euclideanRankSelectedProductCoordinate ... (A.center i) (A.center i)).snd
  (r i)
```

A fully unconditional composition would require either:

1. retaining compatible radii and these containments in
   `ZeroFibreAnchoredSliceAllocation`; or
2. parameterizing the refined local-section constructor by the certified
   radii before it selects its tangent cells.

No other countable ownership or Hausdorff-measure premise is missing.

## Kernel check

Command:

```sh
lake env lean \
  Research/NoiseSelectedRectification/N1GeneralFixedSliceRefinedSubcellArea20260925.lean
```

Both new theorems report:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` or custom axiom.  No registry or ledger file was
modified.
