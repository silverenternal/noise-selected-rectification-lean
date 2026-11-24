# N1 affine explicit physical normalizer semantic audit (2026-09-24)

## Verdict

`passed_scoped` by focused Lean replay.

## Literal-object audit

| role | literal object |
|---|---|
| physical density | `affineExplicitFibrewisePhysicalWeight q` |
| physical reference measure | ambient `volume : Measure (NSRSAmbient 2)` |
| physical coordinate | `affineExplicitProductChart q` |
| coordinate inverse | `affineExplicitProductChartInv q` |
| coordinate density | `affineCoupledDensity p.1 p.2` |
| coordinate measure | `(volume : Measure ℝ).prod volume` |

The whole-plane COV uses the already proved measure-preserving explicit
inverse.  The centre `q` is identical in the physical density, chart, inverse,
and normalizer.  No selected local inverse, live posterior density, canonical
cell, or restricted tube enters the definition.

## Exact-mass audit

The identity

```text
affineCoupledDensity a t
  = exp (-(a+t)^2) * exp (-t^2)
```

is proved in `ℝ≥0∞` for the existing coupled density.  Tonelli integrates in
the normal variable first.  For fixed `t`, invariance of Lebesgue measure
under `a ↦ a+t` is the literal determinant-one shear step.  Mathlib's checked
unit Gaussian integral gives `sqrt π` for each factor, and
`(sqrt π)^2 = π` gives

```text
affineExplicitPhysicalNormalizer q = ENNReal.ofReal π.
```

Thus strict positivity and finiteness follow both from their direct proofs
and from the exact value.  Translation of the physical centre does not change
the mass.

## Probability audit

The normalized density is exactly the same physical weight divided by its
own whole-plane normalizer, equivalently by `ENNReal.ofReal π`.  Its
`lintegral` against the same ambient `volume` is one.  Therefore

```text
volume.withDensity (affineExplicitNormalizedPhysicalDensity q)
```

has total mass one and carries a proved `IsProbabilityMeasure` instance
certificate.

## Scope

This probability law normalizes the explicit translated raw affine weight.
It is not identified with the live selected inverse-COV posterior or the
generic NSR-S posterior, and it makes no novelty or priority claim.
