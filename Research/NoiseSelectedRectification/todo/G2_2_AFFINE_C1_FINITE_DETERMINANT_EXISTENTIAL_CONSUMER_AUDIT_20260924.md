# G2-2 affine C1 finite-determinant existential consumer audit (2026-09-24)

## Quantifier audit

The theorem has the order

```text
forall Q prior epsilon, epsilon > 0 ->
  exists Q' H N,
    geometric equalities /
    H,N finite /
    (AffineC1DeterminantAnalyticInputs Q' prior epsilon -> bound on Q')
```

The four analytic premises occur strictly inside the scope of `Q'`.  They are
not hypotheses about the original `Q`, and no transport of coordinate
integrability or product-density measurability is inferred from
`Q'.P.cell ⊆ Q.P.cell`.

## Same-object audit

| Object | Retained statement | Consequence |
|---|---|---|
| allocation package | `Q'.P.R = Q.P.R` | same allocation and anchored centre |
| radius | `Q'.P.squareRadius = Q.P.squareRadius / 2` | explicit strict refinement |
| cell | `Q'.P.cell ⊆ Q.P.cell` | physical refinement only |
| area certificate | `Nonempty (AffineSameCrossImageAreaCertificate Q'.P.R.A ... Q'.P.cell 0 0)` | exact canonical indices `(0,0)` remain present |
| determinant constant | `H ≠ ⊤` | finite selected-local-inverse bound supplied upstream |
| normal constant | `N ≠ ⊤` | finite projected-window envelope integral constant |
| charge | `sliceCharge ... 0` | same canonical label zero |

The determinant estimate and final integral both refer to `Q'.P`, not to two
independently selected refinements.

## Analytic-input audit

`AffineC1DeterminantAnalyticInputs Q' prior epsilon` contains exactly:

1. physical integrability on `Q'.P.cell`;
2. coordinate integrability for `Q'.P.cell` under its selected chart;
3. measurability of that exact coordinate preimage; and
4. measurability of the literal frozen-Haar pullback of the live density on
   `Q'`.

No `affineCoupledDensity`, raw seed, or global inverse density occurs.

## Non-claims

The existential consumer does not prove its analytic input structure,
finiteness of `sliceCharge`, uniformity over epsilon or cells, posterior
convergence, novelty, priority, or submission readiness.

