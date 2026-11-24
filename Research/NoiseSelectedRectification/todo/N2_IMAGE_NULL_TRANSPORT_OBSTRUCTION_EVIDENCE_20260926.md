# N2 image-null transport obstruction (2026-09-26)

Module: `N2ImageNullTransportObstruction20260926.lean`

The theorem `source_null_image_not_map_null` is a minimal countermodel for a
generic physical-image route.  Take source measure `μ = δ₁`, the constant map
`f(x)=0`, and the source-null singleton `s={0}`.  Then `μ(s)=0`, while
`map f μ (f '' s)=1`, since the positive source atom at `1` is collapsed into
the image of `s`.  Thus source nullity cannot be pushed to the image of a
source-null set from measurability alone.  An injectivity/fibre-separation
hypothesis (or an equivalent image/preimage transport certificate) is a real
caller obligation for N2 physical image/Hausdorff/coarea transport.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2ImageNullTransportObstruction20260926.lean
```

The proof uses only the trusted base axioms (`propext`, `Classical.choice`,
`Quot.sound`) and does not assert any NSR physical image identity.
