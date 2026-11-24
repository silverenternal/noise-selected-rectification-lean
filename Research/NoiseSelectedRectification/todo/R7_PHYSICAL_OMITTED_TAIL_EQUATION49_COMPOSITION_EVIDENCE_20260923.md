# R7 literal physical omitted-tail / equation-(49) composition evidence

- Module: `R7PhysicalOmittedTailEquation49Composition20260923.lean`
- Local verification: `lake env lean Research/NoiseSelectedRectification/R7PhysicalOmittedTailEquation49Composition20260923.lean` passed on 2026-09-23.
- Registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`.

## Verified statement

For every finite `L`, `beta`, cutoff family `T`, index `n`, and proof
`0 ≤ T n`, the theorem
`scalarPhysicalRawMeasure_selectedRootHead_compl_toReal_eq_equation49Tail`
identifies the `toReal` of the literal physical raw mass of the complement of
the selected-root head with

```text
exp(-L) / sqrt(2*pi) *
  integral_{t>0} t^(-1/2) *
    [T n < t] * (1+t)^(-beta) * softCutoff(phase(L,beta,sqrt t)) dt.
```

The proof uses the actual physical complement/tail equality, finiteness of the
physical raw measure to obtain outer-kernel integrability, ENNReal-to-real
conversion, the nullity of the origin for Lebesgue measure, and both square
inverse branches.  It does not state a posterior-TV limit or a general
nonlinear NSR theorem.
