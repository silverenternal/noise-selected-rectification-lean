# R7 exact physical normalizer / phase bridge (2026-09-18)

`R7PhysicalNormalizerPhaseBridge20260918.lean` defines the literal scalar
iterated Gaussian prior/likelihood normalizer and proves the finite-parameter
identity

```text
scalarPhysicalIteratedNormalizer L beta
  = exp (-L) / sqrt (2*pi) * scalarEquation49K L beta.
```

The proof is a direct rewrite of the already checked equation-(49) reduction;
the declaration has no `sorryAx` (only `propext`, choice, and quotient
soundness).  This is an exact algebraic bridge and carries no limit or
integrability claim beyond the ambient integral convention.

The file also proves that a nonnegative critical root `T` gives the exact
pointwise fibre value at the physical coordinate `x = sqrt T`, namely
`2^(-1/2)`.  The proof makes the square-coordinate conversion explicit via
`(sqrt T)^2 = T`.

## Scope boundary

The theorem applies only to the repository's literal scalar `d=1, A=1`
iterated model.  The current project does not provide an identification of a
general NSR-S physical normalizer with this scalar coefficient/phase family,
nor a phase-limit theorem for the general allocation.  Consequently this atom
does not close the R7 parent gate; that missing model-identification interface
remains explicit.

## Reproducibility

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/R7PhysicalNormalizerPhaseBridge20260918.lean
```

Expected exit status: `0`.
