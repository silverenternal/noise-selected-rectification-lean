# G2-2 affine common-window retained allocation blueprint (2026-09-24)

## Gap

`G2_2AffineFirstCellRetainedPackaging20260924` constructs its allocation cells
through `exists_owned_ambient_ball_restricted_local_section_graph_area`, but
then chooses an independent inverse radius.  Consequently it cannot prove that
the returned `tangentCell i` lies in that inverse window.

## Producer replay

Replay `exists_owned_common_window_tangentBall_borel_pullback_area` while
retaining the inverse equality supplied by
`exists_owned_common_euclidean_topological_zeroSlice_window`.  Propagate that
same radius through the ambient restriction.  For each selected centre, keep:

- `C i = closedBall p0 (r i)` and `C i ⊆ chart.target`;
- `actualZeroSlice = chart.symm` for frozen coordinates in `C i`;
- the local-section outputs `hcellbound` and `hcellcoord`, with
  `hcellcoord : frozenCoordinate (cell i) ⊆ C i`.

Replay the real refined cover, disjointification, floor allocation, continuity,
and Hausdorff reassembly.  Package `C i` directly as
`AffineAnchoredCommonInverseWindow A i` for every `i`.  Retain its positive
radius topologically as `AffineAnchoredCommonInverseNeighborhoodWindow`, so
downstream selected-square shrinking can consume the result.

No caller-supplied allocation, radius, window, containment, or inverse
agreement is admitted.
