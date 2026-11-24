# R7 signed-measure variation API audit (2026-09-23)

Status: **a correct signed-variation convention is now exposed, but it does
not bypass the missing conditional-density/Jordan calculation.** This record
does not identify the result with `physicalDensityTV`, and does not claim a
measure-TV convergence theorem.

## Exact Mathlib API recovered

Mathlib provides `SignedMeasure.totalVariation`, a positive `Measure`, and
for finite measures `μ, ν` provides the Jordan identity

```lean
Measure.toJordanDecomposition_toSignedMeasure_sub
```

whose consequence is kernel-checked in
[`R7SignedMeasureVariationAPIAtom20260923.lean`](../R7SignedMeasureVariationAPIAtom20260923.lean):

\[
 |\mu^{\rm sm}-\nu^{\rm sm}|
   = (\mu-\nu)+(\nu-\mu).
\]

Here the two subtractions are **Mathlib `Measure` subtraction**, rather than
pointwise subtraction of densities. The module defines the explicit
convention

\[
 d_{\rm halfvar}(\mu,\nu)
 =\tfrac12 |\mu^{\rm sm}-\nu^{\rm sm}|(\Omega)
 =\tfrac12\bigl((\mu-\nu)(\Omega)+(\nu-\mu)(\Omega)\bigr).
\]

This is a usable exact signed-measure API atom. Its two declarations compile
with only `propext`, `Classical.choice`, and `Quot.sound`.

## Why it does not close R7 by itself

For the R7 target, \(\nu=\mu[\mid H_n]\), the desired assertion would be
an identity or bound for both measure-subtraction terms in the display above.
Mathlib's available application lemma

```lean
Measure.sub_apply hs hle
```

requires a global domination premise `ν ≤ μ`. That premise fails in the
selected head whenever `0 < μ(H_n) < 1`: conditioning multiplies the head
restriction by `μ(H_n)⁻¹ > 1`. Reversing the measures fails on the complement.
Thus neither subtraction can be evaluated on `univ` by the generic API
without a measurable head/complement Jordan calculation.

The exact mixture theorem is useful but insufficient for that calculation:

\[
 \mu=\mu(H_n)\mu[\mid H_n]+\mu(H_n^c)\mu[\mid H_n^c].
\]

It yields bounded-observable bounds, but it does not give the required
Hahn/Jordan identities for the signed difference. A proof must still show,
with the literal head and complement restrictions, which measure is positive
on each measurable piece and then evaluate the two `Measure.sub` masses.

## Metric boundary

`physicalDensityTV` in
[`R7PhysicalPosteriorCoordinateTVBridge20260923.lean`](../R7PhysicalPosteriorCoordinateTVBridge20260923.lean)
is defined as half an \(L^1\) integral of two explicitly supplied real
densities against an explicitly supplied common reference measure. Mathlib's
`SignedMeasure.totalVariation` supplies neither those densities nor that
common-reference representation. Therefore no rewrite from
`d_halfvar` to `physicalDensityTV` is valid without a separately proved
Radon--Nikodym/common-density bridge.

Likewise, this audit does not introduce a set-supremum metric: no searched
Mathlib theorem supplied an already packaged equality between the above
half-variation convention and a `sup` over measurable events for the
conditional pair. Such an equality can be developed from the Jordan API, but
must state its convention and finite-measure hypotheses explicitly.

## Next exact proof obligation

For `μ = scalarPhysicalPosteriorMeasure n (1/2)` and literal `H_n`, prove a
measurable two-piece Jordan decomposition of
`μ.toSignedMeasure - (μ[|H_n]).toSignedMeasure`. Only after that may one
calculate its variation mass and compare it with the already proved
`μ(H_nᶜ) → 0`. A separate common-reference-density theorem remains necessary
for the project-specific `physicalDensityTV` formulation.
