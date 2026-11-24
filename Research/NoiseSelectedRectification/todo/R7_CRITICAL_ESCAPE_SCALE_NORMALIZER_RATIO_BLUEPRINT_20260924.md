# R7 successor escape-scale / normalizer ratio — 00→01 blueprint

**Stage 00 literal objects.**  For a nonnegative critical-root sequence `T`,
the physical escape theorem uses successor index `n+1`, manuscript scale

```text
A_n = criticalManuscriptEscapeScale (T (n+1)) = log(1+T(n+1)),
```

and the exact equation-(49) denominator

```text
K_n = scalarEquation49K ((n+1 : ℕ) : ℝ) (1/2).
```

These are exactly the `A` and `K` arguments of
`criticalSourceQL ((n+1):ℝ) A r`; no reindexing or proxy normalizer is used.

**Stage 01 proof route.**

1. Compose the registered root ratio `T_n/(2n)→1` with `n↦n+1`.
2. Deduce `(1+T_(n+1))/(n+1)→2`.
3. Use the logarithmic product identity to prove
   `log(1+T_(n+1))/log(n+1)→1`.
4. Compose the registered normalizer ratio `K_n/log n→1` with successors.
5. Divide the two ratios and cancel the common nonzero logarithm eventually.

This avoids the invalid global premise `1≤T 0`; the canonical cutoff-zero
root is zero.
