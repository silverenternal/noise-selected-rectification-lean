# G2-2 affine common-window retained allocation semantic audit (2026-09-24)

## Identity chain

The final `A` is rebuilt by the real affine producer chain: intrinsic floor
windows, `refinedSourceWindowNeighborhood`, `disjointifyCover`, and the local
actual-slice section.  Its centres, ambient cells, tangent cells, literal
`actualZeroSlice`, floor domains, and reassembly integrals are unchanged.

The retained window at index `i` is the literal closed coordinate ball with
radius `r (centers i)` selected before construction of `cell i`.  Target
containment and inverse equality come from the same fixed-source common-window
witness.  The field `tangentCell_frozen_subset` is discharged directly by
`hcellcoord i`; it is not obtained by choosing or shrinking a later radius.
The retained neighborhood proof uses positivity of that same radius.

## Strength over the previous package

`G2_2AffineFirstCellRetainedPackaging20260924` retained an independently
selected label-zero inverse ball, so it correctly declined whole-cell
containment.  The new package returns

```text
commonInverseWindow       : ∀ i, AffineAnchoredCommonInverseWindow A i
commonInverseNeighborhood : ∀ i,
  AffineAnchoredCommonInverseNeighborhoodWindow (commonInverseWindow i)
```

Thus every real returned tangent cell, including label zero, lies in its own
source common window.  The existing label-zero open/centred ambient-cell facts,
floor bounds, continuity, and exact Hausdorff reassembly are also retained.

This result does not assert that disjointified ambient cells are centred for
all indices, nor does it assert canonical-child incidence.
