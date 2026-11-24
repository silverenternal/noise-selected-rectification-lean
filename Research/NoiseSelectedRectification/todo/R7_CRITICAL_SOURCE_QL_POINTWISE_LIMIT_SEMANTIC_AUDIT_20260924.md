# R7 critical source `q_L` pointwise limit — stage 02 semantic audit

**Artifact:** `R7CriticalSourceQLPointwiseLimit20260924.lean`  
**Disposition:** pointwise scalar-density limits passed off the endpoints.

The generic theorems retain the exact successor-indexed triple

```text
criticalSourceQL (((n+1 : ℕ) : ℝ))
  (criticalManuscriptEscapeScale (T (n+1))) r.
```

For `0<r<1` it tends to `1`; for `1<r` it tends to `0`.  The proof expands
the literal `criticalSourceQL` product and combines the previously checked
scale/normalizer ratio, Jacobian correction, and soft-cutoff phase.  The
canonical corollaries instantiate exactly `criticalRootSequence`, its
nonnegativity certificate, and its scalar-root specification.

These are scalar pointwise theorems.  They do not change the carrier to
`EscapeSign × ℝ`, do not yet install the factor `1/2` required by the two
counting-measure sign branches, and do not prove the endpoint-null or
almost-everywhere statement against `escapePositiveReference`.  Consequently
they do not by themselves establish `L¹` or conventional setwise-TV
convergence of the actual pushed-forward posterior.
