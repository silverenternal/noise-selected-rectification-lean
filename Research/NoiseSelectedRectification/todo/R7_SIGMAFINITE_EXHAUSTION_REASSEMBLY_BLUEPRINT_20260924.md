# R7 countable-exhaustion reassembly blueprint (2026-09-24)

## Claim boundary

This atom isolates the **measure-theoretic reassembly** part of the remaining
R7 logarithmic-coordinate step.  It does not prove a branch Jacobian formula.

Let `f : α → β`, let `μ` and `ν` be measures, and let measurable target
windows `W n` cover `univ`.  The exact local interface is

```lean
Measure.map f (μ.restrict (f ⁻¹' W n)) = ν.restrict (W n).
```

Under that interface, `Measure.map f μ = ν`.  The proof is by
`Measure.restrict_map` and `Measure.ext_of_iUnion_eq_univ`.  It needs no
finiteness or sigma-finiteness assumption: those properties can justify
separate local CoV theorems, but cannot replace equality of every restricted
measure.

## R7 specialization

For `A > 0`, use the countable positive escape windows

```lean
W n = Set.univ ×ˢ Set.Ioc 0 (n : ℝ).
```

Their union is exactly `Set.univ ×ˢ Set.Ioi 0`, the carrier of
`escapePositiveReference`.  Therefore a family of literal local identities

```lean
Measure.map (escapeBaseMap A)
  (r7TaggedSquareSignReference.restrict ((escapeBaseMap A) ⁻¹' W n))
= (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict (W n)
```

together with the source-support equality outside the positive carrier, would yield the missing `GlobalEscapeBaseCOV.pushforward_eq`.  The candidate target support is definitional and will be checked in the implementation.

## Predecessors and failure gate

The existing finite branch transports establish equality with
`Measure.map escapePosBranch (target (Icc a b))` or its negative analogue.
They do **not** identify either side with the restricted candidate density
above.  They hence do not inhabit the new local interface.

A finite-window statement without the exact restricted equality is
insufficient: for example, identities on an arbitrary finite collection of
windows say nothing about measure on their complement.  Likewise, equality
of source/target total mass on each finite window does not provide the
`Measure.restrict_map` identity needed by the extensionality theorem.

Promotion gate: construct the local interface for every `n`, including the
square-to-log Jacobian and both signs, then use the checked reassembly theorem.
Until then `GlobalEscapeBaseCOV` remains uninhabited and no conventional
`L¹`/TV conclusion is available.
