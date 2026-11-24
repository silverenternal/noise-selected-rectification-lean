# G2-2 affine selected-derivative/raw-preimage middleware blueprint (2026-09-24)

## Exact typed goal

Let `cell` be the selected global-coordinate square at `q`, `chart` the
actual Euclidean rank-selected chart, and `e` its actual derivative
equivalence.  The RN source has type

```lean
C = e ⁻¹' (chart '' cell) : Set Plane.
```

The raw ambient tube set has type

```lean
affineExplicitRawRectangle R S : Set Plane.
```

The available square-to-raw theorem can only be functorially lifted to

```lean
C ⊆ e ⁻¹' (chart '' affineExplicitRawRectangle R S)
```

with `R = |global(q).1| + δ` and `S = |global(q).2| + δ`.

## Atomic route

1. Use the registered physical-source inclusion `cell ⊆ raw`.
2. Apply monotonicity of `chart '' ·`.
3. Apply monotonicity of `e ⁻¹' ·`.
4. Use `Measure.restrict_restrict_of_subset` to state the corresponding
   restriction equality on the derivative-coordinate side.

## Failure gate

The target set in this result is `e ⁻¹' (chart '' raw)`, not `raw`.
Establishing equality with, or containment in, `affineExplicitRawRectangle`
would require an additional relation between the actual selected chart/
derivative map and the global raw coordinate.  This middleware supplies no
such relation, density equality, ambient COV replacement, allocation,
base-footprint, or slice-charge result.
