# G1-2 Euclidean chart transition and common-window audit

Date: 2026-09-15

Status: **passed for the ordinary physical-overlap transition; blocked as a route to a common physical normal window, saturation, or charge redistribution.**

## Exact conclusion

After `P2NSRSFiniteOwnedEuclideanInverseWindows.exists_common_pos_radius_owned_euclideanLocalInverseBalls`, we tested whether the local inverse API determines chart transitions or turns that scalar radius into one physical normal window.

It determines the first in the ordinary atlas sense. For centres `x` and `y`, the new kernel-checked definition

```lean
euclideanRankSelectedChartTransition f hf x y :=
  (euclideanRankSelectedProductChart f hf x).symm.trans
    (euclideanRankSelectedProductChart f hf y)
```

is an `OpenPartialHomeomorph` from the dependent coordinate space at `x` to that at `y`. Its source is exactly `chart_x.target intersect chart_x.symm^{-1}(chart_y.source)`. On that source,

```text
chart_y.symm (transition_xy q) = chart_x.symm q.
```

This is a derived, verifiable ambient-overlap compatibility. It has no transition, allocation, cover, or measure witness as input.

## Kernel evidence

`P2NSRSEuclideanChartTransition.lean` provides:

1. `euclideanRankSelectedChartTransition`;
2. `euclideanRankSelectedChartTransition_source`;
3. `euclideanRankSelectedChartTransition_physical_mem_source`; and
4. `euclideanRankSelectedChartTransition_inverse_apply`.

The last result is the partial-homeomorph left-inverse law after its exact source identity. The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

## Boundary and finite falsification

The coordinate type is `WithLp 2 (range(DF(x)) x ker(D(derivativeRangeResidual_x)(x)))`, so it depends on the centre. The finite-radius theorem supplies one positive number, not a literal common coordinate ball or normal-bundle trivialisation.

For the affine submersion `F(s,n) = n` with target `0`, take `x0 = (0,0)` and `x1 = (1/2,0)`. Under the natural vector-space identification,

```text
chart_x0(s,n) = (n,s),
chart_x1(s,n) = (n,s - 1/2),
transition_x0x1(n,t) = (n,t - 1/2).
```

Thus, even when physical images overlap, inverse charts are not equal at a naively shared coordinate. The transition is required. With centres `(0,0)` and `(2,0)` and local windows of radius below `1/2`, physical images are disjoint, so a common scalar radius cannot imply pairwise physical overlap or a shared physical window for an arbitrary finite head.

## Remaining bridge

This topological compatibility does not derive Borel overlap domains for a countable atlas; normal-slice, Gram, or Gaussian-volume transport; a physical tube covering an allocated ambient head; normal saturation or exact/a.e. single-use reassembly; or the relative physical/Hausdorff coarea comparison. The smallest missing structure remains a **derived measurable physical allocation** with Borel overlap partition, normal-slice transport or relative coarea, and resulting section control. Adding these as an NSR-S premise would merely restate G1-2/G2-2.

## Reproduction and gate effect

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSEuclideanChartTransition.lean
lake build Research.NoiseSelectedRectification.P2NSRSEuclideanChartTransition
lake env lean scripts/NSRTrustedBoundary.lean
```

The four focused declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The registered build passed 2959 jobs and the boundary replay checked 11194 `VPSP` declarations. This closes only a local atlas-compatibility predecessor; G1-2, G2-1, and G2-2 remain open and no manuscript or priority status changes.

## Independent replay

On 2026-09-15, a separate root session reran

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSEuclideanChartTransition.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

from the repository root.  The focused check printed the same three standard
trusted axioms for each of the four declarations, and the boundary replay
completed with `NSR transitive trusted boundary checked 11194 VPSP
declarations`.  This independently verifies the local Lean registration and
trusted boundary only; it does not alter the stated G1-2/G2 status or turn
the affine counterexample into a constructive allocation result.
