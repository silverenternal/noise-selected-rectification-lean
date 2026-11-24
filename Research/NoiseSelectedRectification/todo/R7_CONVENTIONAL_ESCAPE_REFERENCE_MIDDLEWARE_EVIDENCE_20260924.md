# R7 discrete sign × escape reference middleware — 2026-09-24

## Atomic claim

`R7ConventionalEscapeCoordinateReference20260924.lean` now gives a named
measurable target and projection before any convergence assertion.  It defines

```text
EscapeSign       := Bool
escapeReference  := count × volume
E_A((t,s),u)     := (if 0 ≤ s then true else false, log(1+t)/A).
```

`measurable_escapeMap` holds for every real `A`; consequently
`measurable_escapeMap_of_pos` gives the requested manuscript-scale case
`A > 0`.  The latter positivity condition identifies the intended coordinate
scale but is not needed merely for Borel measurability.

The module also proves the reusable transport algebra

```text
map E_A (map f μ) = map (E_A ∘ f) μ
```

for any measurable tagged map `f`, and specializes it to
`r7PhysicalToTaggedMap L beta`.

## Checked boundary

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R7ConventionalEscapeCoordinateReference20260924.lean
```

completed on 2026-09-24.  Every printed theorem has only Lean's standard
logical axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, new
axiom, or unchecked analytic premise is used.

## Exact remaining Fubini blocker

This atom does **not** prove a statement of the form

```text
map E_A (r7TaggedTargetReference.withDensity D)
  = escapeReference.withDensity d_A.
```

That equality needs a newly constructed marginal density `d_A` and a proof
that it is the integral, on each discrete-sign fibre, of the joint tagged
density against the appropriate conditional normal reference.  In concrete
terms the missing theorem must account for all of:

1. the actual pushed-forward tagged reference rather than an assumed product
   `count × volume × volume` reference;
2. integration of the omitted normal coordinate;
3. the square-coordinate Jacobian and the sign branch convention;
4. the measurable fibre/disintegration (or an equivalent Fubini computation);
5. the `A`-dependent real escape transformation.

`Measure.map_map` proves only map composition and cannot create this marginal
`withDensity` identity.  Thus no manuscript TV, marginal `L¹`, uniform law,
or convergence claim follows from this middleware.
