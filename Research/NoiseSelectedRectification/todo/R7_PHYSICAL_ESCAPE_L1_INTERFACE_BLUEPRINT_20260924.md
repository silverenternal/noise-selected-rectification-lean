# R7 physical-to-escape `L1` interface blueprint

**Stage:** 00 theorem design. **Status:** passed locally.

## Exact question

For the literal scalar R7 posterior and separately normalized selected-head
candidate, can the already checked coordinate chain be composed without
changing any map, measure, density, cutoff, or index?

The source objects are the two real densities on
`scalarPhysicalReferenceMeasure`:

- `scalarPhysicalPosteriorDensity L beta`;
- `r7SelectedRootPhysicalCandidateDensity L beta T n`.

The map chain is exactly

`r7PhysicalToTaggedMap L beta`, normal marginalisation, then
`escapeBaseMap A`,

and the final common reference is exactly

`escapePositiveReference.withDensity (escapeSquareLogDensity A)`.

The final densities are the `toReal` forms of
`escapeInverseDensity A (taggedNormalMarginal D)` and
`escapeInverseDensity A (taggedNormalMarginal Q)`.

## Atomic statement

For `A > 0` and positive selected-head raw mass, prove that the final escape
density half-`L1` is bounded by the literal physical density half-`L1`.
Then instantiate `A` by the moving value
`criticalManuscriptEscapeScale (T (n+1))`, bound the result by the exact
equation-(49) post-root tail divided by its physical normalizer, and prove
convergence to zero along the supplied critical successor roots.

## Proof skeleton

1. Use `R7EscapeL1BaseTransport20260924` to preserve the normal-marginal
   discrepancy under the checked escape CoV.
2. Use `R7NormalMarginalToReal20260924` to contract the tagged three-variable
   discrepancy under normal marginalisation.
3. Use `R7PhysicalTaggedDensityL1Agreement20260924` to identify that tagged
   discrepancy with the literal physical discrepancy.
4. Squeeze the moving-scale escape error by the already proved literal
   physical critical endpoint.
5. Instantiate both root hypotheses with the canonical sequence constructed
   by `R7CriticalRootSelection20260924`.

No equality is requested across marginalisation: normal marginalisation can
strictly lose information.
