# R7 weighted base-reference escape transport: atomic blueprint

**Status:** passed as a conditional middleware; posterior factorization remains open.

## Exact question

Given the newly checked unweighted base-reference CoV, can a source density be
transported through `escapeBaseMap` without treating an arbitrary square/sign
density as an escape density?

## Required premise and proof

The source density must factor as `density ∘ escapeBaseMap A`, with
`density` measurable, either literally or almost everywhere for the actual
square/sign reference. Under that premise, apply the checked generic
`map_withDensity_comp`, then the checked `R7TaggedLocalEscapeCOV20260924.global`.
For a tagged-normal density, first use the existing Fubini marginal theorem
and retain the same explicit factorization premise for `taggedNormalMarginal`.

## Failure gate

Do not instantiate this theorem for `D`, `Q`, or their normal marginals unless
the required factorization has been separately proved.  The unweighted CoV
alone does not give it.
