# R7 canonical full escape density AE limit — 00→01 blueprint

**Stage 00 literal object lock.**  Work on the exact carrier
`EscapeSign × ℝ` with the fixed reference `escapePositiveReference`.  At the
canonical successor index, the real density is

```text
(fullEscapeReferenceDensity
  (((n+1 : ℕ) : ℝ)) (1/2)
  (criticalManuscriptEscapeScale (criticalRootSequence (n+1))) z).toReal.
```

The target on that same carrier and reference is exactly
`uniformEscapeTargetDensity z`, equal to `1/2` on each Boolean sign branch
when `0<z.2≤1`, and zero otherwise.  The level, selected root, and manuscript
escape scale all use the same `n+1`; no partial reindexing is allowed.

**Stage 01 proof route.**

1. Prove that under `escapePositiveReference`, the escape coordinate is
   positive almost everywhere and the fibre `r=1` is null.
2. Split every remaining coordinate into `0<r<1` or `1<r`.
3. Apply the exact canonical pointwise limit for `criticalSourceQL`.
4. At every successor index, use the finite-parameter identity
   `fullEscapeReferenceDensity.toReal = criticalSourceQL / 2` with the
   canonical scalar-root, positivity, and equation-(49) certificates.
5. Match the two branches to the literal fair-sign target density.

This stage produces the almost-everywhere hypothesis for Scheffé on the fixed
positive escape reference; it does not change the posterior map or reference.
