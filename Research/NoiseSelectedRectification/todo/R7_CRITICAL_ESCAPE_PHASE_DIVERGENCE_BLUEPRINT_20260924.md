# R7 critical escape phase divergence — 00→01 blueprint

**Stage 00 literal object lock.**  For one scale function `A : ι → ℝ` with
`A → +∞`, the phase is exactly

```text
criticalEscapeG (A i * r) - criticalEscapeG (A i),
criticalEscapeG x = exp x - x.
```

The same `A i` occurs in both terms and the physical coordinate enters as the
literal product `A i * r`.  No root equation, normalizer, measure, map, or
reindexed scale is introduced.

**Stage 01 proof route.**

1. For `0 < r < 1`, put `c=1-r` and factor the phase as
   `exp(A) * (exp(-A*c) - 1 + A*c*exp(-A))`.
2. Prove the bracket tends to `-1`; multiplication by `exp(A)→+∞` gives
   phase convergence to `-∞`.
3. For `1 < r`, put `c=r-1` and factor as
   `exp(A*r) * (1 - exp(-A*c) - A*c*exp(-r*A))`.
4. Prove the bracket tends to `1`; multiplication by `exp(A*r)→+∞` gives
   phase convergence to `+∞`.
5. Compose both results with the already audited literal
   `criticalEscapeDsoft` outer limits.

The interface points `r=0` and `r=1` are deliberately outside these claims.
