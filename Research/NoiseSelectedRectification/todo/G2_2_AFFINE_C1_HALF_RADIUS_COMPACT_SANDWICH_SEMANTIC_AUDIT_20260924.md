# G2-2 affine C1 half-radius compact sandwich semantic audit (2026-09-24)

## Verdict

`passed`.  The module returns the compact set as typed data and derives
coordinate integrability on the exact refined coordinate preimage.

## Literal-object audit

| Object | Construction | Verdict |
|---|---|---|
| allocation | `Q'.P.R = Q.P.R` definitionally in the constructed refinement | retained |
| centre | index-zero centre of the same retained allocation | identical |
| physical cell | global-coordinate square of radius `Q.P.squareRadius / 2` | exact returned `Q'.P.cell` |
| inverse radius | `Q'.inverseRadius = Q.inverseRadius` by construction | retained |
| selected chart | chart at the returned `Q'` centre | identical |
| derivative equivalence | selected derivative equivalence at the same centre | identical |
| local inverse | selected local inverse at the same centre | identical |
| compact set | chart composed with global inverse on the closed half-radius coordinate square | explicit returned `K` |

The proof constructs the half-radius cell directly from `Q.P.R`.  It does not
transport dependent range/kernel subtypes across a merely propositional
allocation equality.

## Sandwich audit

The returned certificate proves literally

```text
selectedChart(Q') '' Q'.P.cell ⊆ K
K ⊆ ball(q0(Q'), Q'.inverseRadius).
```

The first inclusion closes open-square inequalities to the corresponding
closed square.  The second uses the strict half-radius containment of that
closed square in the old open physical cell and the original chart-image
inverse-ball certificate.

## Claims excluded

- no global measurability of the fallback-defined live product density;
- no live-to-coupled density bound;
- no claim for the unshrunk cell `Q.P.cell`;
- no generic G2 or posterior-tail theorem.

