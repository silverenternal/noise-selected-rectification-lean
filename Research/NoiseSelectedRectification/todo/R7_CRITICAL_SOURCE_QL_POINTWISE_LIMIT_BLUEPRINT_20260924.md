# R7 critical source `q_L` pointwise limit — 00→01 blueprint

**Stage 00 literal object and index lock.**  For a nonnegative scalar-root
sequence `T`, every term uses the same successor index:

```text
L_n = ((n+1 : ℕ) : ℝ),
A_n = criticalManuscriptEscapeScale (T (n+1)),
criticalSourceQL L_n A_n r.
```

The scalar-root premise remains
`scalarLogTailPhase 1 (n:ℝ) (1/2) (T n)=0`.  The canonical statements use
the registered `criticalRootSequence` without replacing its zero-index term
or shifting only one of `L`, `T`, and `A`.

**Stage 01 composition route.**

1. Use the exact successor theorem `A_n / scalarEquation49K L_n (1/2) → 1`.
2. Use `criticalEscapeH (A_n*r) → 1` for fixed `r>0`.
3. Use the literal phase results to obtain the `criticalEscapeDsoft` factor
   tending to `1` on `0<r<1` and to `0` on `1<r`.
4. Multiply the three factors in the definition of `criticalSourceQL`.
5. Specialize with `criticalRootSequence_nonneg` and
   `criticalRootSequence_spec`.

No statement is planned at `r=0` or `r=1`; those points belong to the later
almost-everywhere assembly against the fixed escape reference.
