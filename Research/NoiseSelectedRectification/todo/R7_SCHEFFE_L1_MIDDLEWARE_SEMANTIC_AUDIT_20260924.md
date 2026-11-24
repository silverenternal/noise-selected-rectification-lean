# R7 Scheffé `L¹` middleware — stage 02 semantic audit

**Artifact:** `R7ScheffeL1Middleware20260924.lean`  
**Disposition:** generic equal-mass Scheffé lemma passed.

The theorem keeps one literal measure `μ` throughout.  It assumes every
`p n` and `q` is integrable, both are nonnegative almost everywhere,
`p n x → q x` for `μ`-almost every `x`, and

```text
∫ x, p n x ∂μ = ∫ x, q x ∂μ
```

for every `n`.  Its conclusion is exactly convergence to zero of
`∫ x, |p n x-q x| ∂μ`.

The proof uses the deficit `(q-p n)⁺` under the same `μ`; it neither changes
densities on an untracked carrier nor infers mass convergence from a proxy.
The module is deliberately generic: it does not mention
`escapePositiveReference`, `fullEscapeReferenceDensity`,
`uniformEscapeTargetDensity`, the physical escape map, or successor root
indices.  Those literal identifications and the required a.e. convergence
must be supplied by a later application theorem.
