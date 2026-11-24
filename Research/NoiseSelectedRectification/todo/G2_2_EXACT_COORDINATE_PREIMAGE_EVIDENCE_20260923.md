# G2-2 exact coordinate-preimage evidence — 2026-09-23

## Registered artifact

`G2_2CoordinateCellExactPreimage20260923.lean` is registered in both
`FlowAArchitectureProofs` source lists and `scripts/NSRTrustedBoundary.lean`.

For a clean NSR-S fibre skeleton, source point `x`, and arbitrary physical
subcell `cell`, define

```lean
chart := euclideanRankSelectedProductChart data.forward hf x
e     := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
T w   := WithLp.ofLp (e w)
coordinateCell := e ⁻¹' (chart '' cell)
productCell := canonicalOwnedCoordinateSubcell data hclean x cell
```

The registered theorem proves exactly

```lean
coordinateCell = T ⁻¹' productCell.
```

## Proof boundary

The proof first establishes injectivity of `T`, using
`WithLp.toLp 2 (T w) = e w` and injectivity of `e`. It then combines this
with the pre-existing exact image identity
`T '' coordinateCell = productCell`, applying `Set.preimage_image_eq`.

This is a set-level fact and applies to allocated refined cells only through
their being instances of `cell`. It neither assumes nor proves that an
arbitrary cell is a product rectangle.

## Verification

Focused compilation and targeted registered Lake build succeed. The two
printed axiom reports list only `propext`, `Classical.choice`, and
`Quot.sound`. The registered trusted-boundary import replay checks 13,119
VPSP declarations. The companion semantic boundary is [the audit](G2_2_EXACT_COORDINATE_PREIMAGE_AUDIT_20260923.md).

## Remaining gate

The result discharges only the literal `hcell` premise in the generic
nonlinear product-disintegration interface. It does not establish the
interface's global weighted pushforward

```lean
Measure.map T (μ.withDensity J) = κ.
```

In particular it does not infer a normal×tangent product-measure identity,
absorb a normal Gram determinant, prove a nonlinear Radon--Nikodym formula,
or transport Gaussian mass. Those measure-level obligations remain blocked;
G2-2 stays `in_progress`.
