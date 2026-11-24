# R7 canonical posterior-to-uniform escape TV limit — 00→01 blueprint

**Stage 00 literal endpoint lock.**  For each canonical successor index set

```text
L_n = ((n+1 : ℕ) : ℝ),
A_n = criticalManuscriptEscapeScale (criticalRootSequence (n+1)),
β = 1/2.
```

On the fixed `escapePositiveReference`, compare the literal real densities

```text
(fullEscapeReferenceDensity L_n β A_n z).toReal
uniformEscapeTargetDensity z
```

through the integrand
`|(fullEscapeReferenceDensity L_n β A_n z).toReal -
uniformEscapeTargetDensity z|`.

The final measure is the actual scalar physical posterior first mapped by
`r7PhysicalToTaggedMap L_n β` and then by `escapeProjected A_n`.  Its target
is exactly `uniformEscapeTargetMeasure`.  The endpoint metric is
`sSup (measureEventDiscrepancies actual target)`, the conventional supremum
over measurable events.

**Stage 01 assembly route.**

1. Apply the fixed-reference Scheffé lemma using the exact AE result and both
   probability-density certificates to obtain literal `L¹→0`.
2. Multiply by `1/2` to obtain convergence of `physicalDensityTV` to zero.
3. Use `actualFullToUniformSetwiseTV_eq_densityTV` at every identical
   `(L_n,β,A_n)` to transport the result to the actual pushed-forward
   physical posterior.

No D–Q estimate or surrogate selected-head measure enters this endpoint.
