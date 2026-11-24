# N1 posterior candidate-restriction error evidence (2026-09-24)

`N1AffinePosteriorCandidateRestrictionError20260924.lean` proves a generic
eventwise conditioning estimate and its literal affine N1 instance.

For a probability law, a measurable event `A` of positive mass, and every
measurable event `S`, the module proves

```text
|law.real S - (affineNormalizeMeasure (law.restrict A)).real S|
  <= law.real Aᶜ.
```

The constant is one, so this is the measurable-event supremum/total-variation
bound with the omitted complement mass as the only error.  The Lean proof
derives the exact normalized-restriction formula, splits `S` into its `A` and
`Aᶜ` parts, and proves the scalar inequality without an analytic oracle.

The affine specialization proves that the genuine residual posterior gives
positive mass to the literal refined candidate union and applies the generic
bound to that same union.  Together with
`N1AffineFullPosteriorCandidateUnionMiddleware20260924`, the restricted
numerator in this conditional law is exactly the complete numerator behind
the refined owned source.

Focused Lean compilation passed.  All four printed declarations depend only
on `propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx`.

The root integration owner performed registration and the aggregate build.
