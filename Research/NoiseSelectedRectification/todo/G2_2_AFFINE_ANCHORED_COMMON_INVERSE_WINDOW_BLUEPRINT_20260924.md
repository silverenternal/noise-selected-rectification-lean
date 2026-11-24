# G2-2 affine anchored common inverse-window blueprint (2026-09-24)

## Construction retained upstream

`exists_owned_common_euclidean_topological_zeroSlice_window` constructs a
coordinate window `C` such that:

1. `C` lies in the target of the exact selected Euclidean chart;
2. on frozen coordinates in `C`, `actualZeroSlice` equals that chart's inverse.

The local area construction uses this fact internally.  The parameterized
anchored allocation returns continuity and image identities but does not
retain `C` or the inverse agreement.

## Minimal structure

`AffineAnchoredCommonInverseWindow A i` retains:

- a coordinate `window`;
- `window ⊆ chart.target`;
- exact `actualZeroSlice = chart.symm ∘ frozenCoordinate` on the window;
- frozen-coordinate containment of anchored `tangentCell i`.

## Atomic deductions

For any tangent subset whose frozen coordinates lie in `window`, chart-inverse
injectivity and injectivity of `t ↦ (p₀.fst,t)` imply injectivity of the
literal actual-zero-slice map.

Adding selected-footprint frozen-window containment and same-index physical
base image incidence constructs `AffineAnchoredBaseFootprintAlignment`, hence
proves `footprint ⊆ tangentCell i`.
