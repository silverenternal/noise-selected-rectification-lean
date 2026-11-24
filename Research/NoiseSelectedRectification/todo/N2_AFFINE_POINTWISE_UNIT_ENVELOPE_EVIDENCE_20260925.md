# N2 affine pointwise unit envelope evidence (2026-09-25)

Artifact: `Research/NoiseSelectedRectification/N2AffinePointwiseUnitEnvelope20260925.lean`.

The literal affine physical weight is
`ENNReal.ofReal (exp (-((a+t)^2+t^2)))` after the explicit translated
product chart.  The new theorem
`affineExplicitFibrewisePhysicalWeight_le_one` proves pointwise that this
weight is at most one, using nonnegativity of both squares.  The companion
`lintegral_affineExplicitFibrewisePhysicalWeight_le_volume` proves, on every
measurable physical set, that its restricted integral is bounded by the set's
Lebesgue volume.

This is an epsilon-independent affine majorant atom and can be used on any
finite-measure affine physical subcell.  It does not identify generic
promoted allocation cells with affine chart images, nor does it instantiate
the generic physical `Spec`; those transport obligations remain open.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/N2AffinePointwiseUnitEnvelope20260925.lean
```

Passed with no `sorry`, `admit`, or `sorryAx`; printed declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.
