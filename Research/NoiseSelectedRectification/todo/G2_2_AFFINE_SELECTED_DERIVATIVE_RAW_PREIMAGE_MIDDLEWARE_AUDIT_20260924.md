# G2-2 affine selected-derivative/raw-preimage middleware audit (2026-09-24)

## Passed type match

For the same `q` and `δ`, Lean proves

```lean
e ⁻¹' (chart '' cell) ⊆
  e ⁻¹' (chart '' affineExplicitRawRectangle
    (|global(q).1| + δ) (|global(q).2| + δ))
```

and therefore, for every `J : Plane → ℝ≥0∞`, proves the literal
derivative-coordinate restriction identity

```lean
((volume.restrict D).restrict C).withDensity J =
  (volume.restrict C).withDensity J.
```

Here `C` is the selected RN source and `D` is the displayed
derivative-chart/raw-preimage set.

## Remaining obstruction

`D` is not the N1 raw-tube domain.  The N1 domain is the ambient set
`affineExplicitRawRectangle R S`, defined with
`affineSheetGlobalProductCoordinate`; `D` uses the actual selected `chart`
and the actual derivative equivalence `e`.  The result thus cannot rewrite
the N1 raw integral, restrict its measure, or feed its raw density into the
G2 RN transport.  No comparison between those maps has been supplied.

The raw radii also depend on the selected centre and side radius, so this
does not identify a prescribed fixed raw tube.  The separate live-density and
base-charge gaps remain unchanged.
