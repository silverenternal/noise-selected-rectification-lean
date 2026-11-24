# R7 canonical posterior-to-uniform escape TV limit — stage 02 semantic audit

**Artifact:** `R7CanonicalUniformEscapeTVLimit20260924.lean`  
**Disposition:** final canonical conventional-TV endpoint passed.

The `L¹` theorem integrates the literal difference of
`fullEscapeReferenceDensity.toReal` and `uniformEscapeTargetDensity` against
the single fixed `escapePositiveReference`.  Integrability, nonnegativity,
and equal mass one are supplied by the exact probability-density
certificates; pointwise convergence is the audited canonical AE theorem.

The intermediate `physicalDensityTV` is precisely one half of this same
`L¹` integral.  The final theorem then uses the established pointwise
identity with the conventional event discrepancy of the actual measure

```text
escapeProjected A_n
  (Measure.map (r7PhysicalToTaggedMap L_n (1/2))
    (scalarPhysicalPosteriorMeasure L_n (1/2)))
```

against `uniformEscapeTargetMeasure`.  Here
`L_n=((n+1:ℕ):ℝ)` and
`A_n=criticalManuscriptEscapeScale (criticalRootSequence (n+1))` everywhere.
The map order, inverse scale, temperature parameter, and successor indexing
are unchanged across the density and measure formulations.

Thus the proved endpoint is convergence to zero of the supremum over
measurable-event discrepancies for the actual pushed-forward canonical
posterior.  The argument does not relabel D–Q convergence and does not claim
an unshifted or arbitrary-root version.
