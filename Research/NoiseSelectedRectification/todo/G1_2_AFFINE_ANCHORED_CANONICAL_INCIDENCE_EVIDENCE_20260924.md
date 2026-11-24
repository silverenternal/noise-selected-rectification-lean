# Affine anchored-slice / canonical-region incidence — evidence (2026-09-24)

## Scope and result

`G1_2AffineAnchoredCanonicalIncidence20260924.lean` closes the earliest
literal incidence available between the existing affine anchored allocation
and the project-defined canonical physical **region**.  For every returned
anchored child `i`, it proves

```text
actualZeroSlice(center i) '' tangentCell i ⊆ canonicalPhysicalRegion.
```

The proof is direct: the allocation already exports the exact identity

```text
actualZeroSlice(center i) '' tangentCell i = ambientCell i ∩ zeroFibre,
```

and `zeroFibre_subset_canonicalPhysicalRegion` is already geometry-derived.
It also exports the equivalent tangent-preimage inclusion and shows that
intersecting a child with the singleton canonical-envelope piece returns that
child unchanged.

## Boundary

This is not an `AnchoredCanonicalSliceBridge`.  It gives containment in the
union region, while that bridge requires a *single child* of the independently
chosen disjoint near-level canonical allocation to contain a whole anchored
slice.  The latter can split one anchored image over multiple cells.  The
result does not claim selected strict-IFT source containment, a canonical
allocation correspondence, `sliceCharge`, frozen-Haar transport, canonical
nonescape, or any posterior/NSR-S conclusion.

## Checked declarations

- `affineSliceImage_subset_canonicalPhysicalRegion`
- `affineTangentCell_subset_preimage_canonicalPhysicalRegion`
- `affineJointCell_canonicalPhysicalRegion_eq_tangentCell`

## Focused verification

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/G1_2AffineAnchoredCanonicalIncidence20260924.lean
```

The module prints only standard Lean trusted closure (`propext`,
`Classical.choice`, `Quot.sound`).  It is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`; full replay is recorded separately after
its completion.
