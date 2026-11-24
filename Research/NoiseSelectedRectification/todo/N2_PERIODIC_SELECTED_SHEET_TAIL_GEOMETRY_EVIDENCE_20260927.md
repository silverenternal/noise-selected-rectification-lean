# Same-region periodic selected sheet-tail geometry

`N2PeriodicSelectedSheetTailGeometry20260927.lean` composes the finite
initial head of the **original** periodic canonical selected allocation
with its positive-thickness physical rectangle. For each compact tangent
core `[-R,R]`, it finds a selected head `N` and `δ>0` such that the **same
later selected cells**, restricted to the literal sheet tube, lie in the
union of two named physical regions:

```text
periodicSheetPhysicalTangentTail R ∪ periodicSheetNormalBand (δ/2).
```

The half-radius accounts for the boundary of the covered open normal ball.
The first region has the uniform `epsilon`-normalized physical likelihood
bound proved in `N2PeriodicSheetRescaledTangentTail20260927.lean`; the
second has the existing Gaussian energy barrier in
`P1PeriodicMixedCodimensionSelection.lean`. The module now also proves
that a fixed positive-width normal-band mass divided by `epsilon` tends to
zero. Applying the existing overlap-safe integral union inequality to the
**same selected sheet subset** gives an eventual finite-head normalized
sheet-tail bound. Finally, the pre-existing full physical sheet-tube
complement is `o(epsilon)`; an exact integral decomposition yields the
eventual bound for the **entire later selected physical tail** in raw pair
coordinates, conditional on `hnonescape` and nonempty zero fibre.

This is a strong concrete periodic N2 tail, but it is still stated for the
raw-pair physical density `periodicPosteriorDensity`. The final handoff to
the literal NSR-S Gaussian-prior likelihood set integral on the Euclidean
plane, including the prior normalizing constant, must be recorded as an
exact restricted measure transport before promoting a generic posterior
caller. The result does not prove an owner-`G_q` controlled theorem for the
unrestricted nonlinear class.

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedSheetTailGeometry20260927.lean
```

All five printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.
