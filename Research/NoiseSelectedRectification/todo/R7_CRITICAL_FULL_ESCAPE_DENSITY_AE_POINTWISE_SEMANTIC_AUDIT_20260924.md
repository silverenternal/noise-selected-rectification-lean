# R7 canonical full escape density AE limit — stage 02 semantic audit

**Artifact:** `R7CriticalFullEscapeDensityAEPointwise20260924.lean`  
**Disposition:** passed.

The theorem is stated directly almost everywhere with respect to
`escapePositiveReference`, not volume on an ambient proxy carrier.  The
restriction supplies `r>0`; the only additional excluded fibre is `r=1`,
which is null.  The Boolean sign coordinate is retained throughout.

For every `n`, the integrand is the literal real conversion of

```text
fullEscapeReferenceDensity (((n+1 : ℕ) : ℝ)) (1/2)
  (criticalManuscriptEscapeScale (criticalRootSequence (n+1))) z.
```

The proof uses the exact scalar-root identity to identify it with
`criticalSourceQL ... z.2 / 2`; the factor `1/2` agrees with counting measure
on the two sign branches.  Its limit is the already normalized
`uniformEscapeTargetDensity z`.

The result closes the R7-specific AE pointwise premise.  It is not itself an
integral, half-`L¹`, measure-map, or event-supremum statement; those are
assembled in the canonical endpoint module.
