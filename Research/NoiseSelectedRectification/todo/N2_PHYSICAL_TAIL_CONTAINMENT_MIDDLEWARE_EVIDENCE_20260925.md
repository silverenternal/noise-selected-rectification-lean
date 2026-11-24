# Conditional physical-tail transfer (2026-09-25)

`P2NSRSPhysicalTailContainmentMiddleware20260925.lean` proves the exact
transfer needed to connect normal tails to physical allocation tails.  Given

```text
A ⊆ Xi '' C
```

for a physical tail `A` and a coordinate tail `C`, together with nonnegativity
and integrability on the image, an exact same-cell COV identity, and an
integrable Jacobian-weighted majorant `H`, it proves

```text
∫ A g ≤ ∫ (e ⁻¹' C) H.
```

The proof is `setIntegral_mono_set` followed by the normal-to-physical COV
majorant adapter.  The containment hypothesis is deliberately explicit: the
current certified/disjointified allocation data do not yet establish that a
physical allocation complement lies in the image of a normal closed-ball
complement.  This is therefore a conditional middleware result, not a global
physical-tail theorem.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSPhysicalTailContainmentMiddleware20260925.lean
```

The declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`.
