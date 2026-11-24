# G2-2 nonlinear product-disintegration audit — 2026-09-23

## Scope

`G2_2NonlinearProductDisintegrationInterface20260923.lean` isolates the measure-level statement a nonlinear inverse-coordinate calculation needs after fixed-base rectangular normal/tangent calibration.

## Checked result

For measurable `T : X → P`, source measure `μ`, target product measure `κ`, and measurable Jacobian/RN density `J`, it proves that

```lean
Measure.map T (μ.withDensity J) = κ
sourceCell = T ⁻¹' productCell
```

imply

```lean
Measure.map T ((μ.restrict sourceCell).withDensity J) =
  κ.restrict productCell
```

and, for measurable product density `w`,

```text
∫_{productCell} w dκ = ∫_{sourceCell} J(x) w(T x) dμ.
```

Focused compilation passed using only standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Relation to existing work

- `G2_2NormalTangentProductHausdorffCalibration20260923.lean` supplies linear rectangular normal/tangent calibration, including the normal-Gram factor.
- `G2_2CrossTypeRNCalibration20260923.lean` fixes determinant direction for the rank-selected linear closing assembly.
- `G2_2RefinedEuclideanProductMeasureTransport20260923.lean` currently requires a raw restricted-pushforward equality.

This atom gives the correct replacement route: prove a **global weighted** nonlinear pushforward identity and exact preimage relation, then derive the restricted cell transport. It never assumes unweighted product-volume transport.

## Remaining NSR-S obligations

The current allocation definitions provide neither a global equality
`Measure.map T (volume.withDensity J) = μN.prod μT` for a chosen nonlinear rank-selected coordinate map nor exact preimage equality for the allocated Borel subcell. Existing canonical/Euclidean transition lemmas are set-image identities only. Therefore this is a conditional bridge, not a G2-2 closure or NSR-S disintegration theorem.

## Next proof target

Instantiate `T` with a fully specified rank-selected coordinate map; prove its weighted global COV identity with cross-type Haar/RN calibration; then establish preimage equality for allocation cells, or retain a restricted-pushforward certificate if that identity fails.
