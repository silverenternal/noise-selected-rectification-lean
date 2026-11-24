# R7 tagged-normal marginal Fubini evidence — 2026-09-24

## Blueprint

The conventional escape coordinate forgets the tagged normal variable.  The
first required atom is therefore a Fubini marginalization on the *actual*
tagged reference, before any claim about a conventional sign-by-escape
Lebesgue reference.

## Audited reference

`r7TaggedTargetReference` is definitionally the pushforward of
`volume.prod volume` under

```lean
squareSignJointMap (x, u) = (squareSignMap x, u).
```

It has the proved product presentation

```lean
r7TaggedTargetReference =
  (Measure.map squareSignMap volume).prod volume.
```

Thus the normal coordinate is genuinely a product Lebesgue factor.  The
square/sign factor is *not* silently replaced by `Measure.count.prod volume`.

## Registered Lean atom

`R7EscapeNormalMarginalFubini20260924.lean` proves, for a measurable density
`ρ` on `μ.prod ν`,

```lean
Measure.map Prod.fst ((μ.prod ν).withDensity ρ) =
  μ.withDensity (fun x => ∫⁻ y, ρ (x, y) ∂ν).
```

It then specializes the formula to the actual tagged reference and proves

```lean
escapeProjected A (r7TaggedTargetReference.withDensity ρ) =
  Measure.map (escapeBaseMap A)
    (r7TaggedSquareSignReference.withDensity (taggedNormalMarginal ρ)).
```

This is an exact pushforward/Fubini identity.  It applies in particular once a
chosen R7 tagged law has been identified as `withDensity ρ` on the named
reference.  The module also specializes it to the existing normalized full
tagged law, replacing `ρ` by `D L beta`.

## Boundary and next atomic obligation

The result does **not** prove a `withDensity` representation over
`escapeReference = Measure.count.prod volume`, nor any manuscript TV or
`L¹` conclusion.  To reach that reference, the remaining separate atom must
prove the one-dimensional branchwise change-of-variables for

```text
(t, real-sign) ↦ (Bool-sign, log (1 + t) / A),  t ≥ 0,
```

including its scale/Jacobian and treatment of the zero fibre.  Only after that
transport is proved may the normal marginal above be presented as a density on
the conventional escape reference.

## Replay

```sh
lake env lean Research/NoiseSelectedRectification/R7EscapeNormalMarginalFubini20260924.lean
```

The module emits `#print axioms` for all exported atoms.  Focused replay on
2026-09-24 completed with no `sorryAx` in those outputs.
