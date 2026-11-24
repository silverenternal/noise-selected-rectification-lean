# G2-2 affine C1 compact-sandwich same-cross-image blueprint — 2026-09-24

## Objective

Use the existing half-radius compact sandwich and determinant bound on one
literal `Q'`, but retain the exact weighted `(0,0)` affine cross-image at the
end of the normal-tube calculation.

## Exact chain

1. Construct `Q'` once with
   `Q'.P.R = Q.P.R`, half radius, and `Q'.P.cell ⊆ Q.P.cell`.
2. On that same `Q'`, obtain the compact determinant bound `H`.
3. Reuse the existing physical and coordinate integrability, coordinate-cell
   measurability, live product-density measurability, inverse-COV window,
   cylinder, determinant envelope, and normal-window integral producers.
4. Invoke the same-cross-image consumer before any weakening to
   `sliceCharge 0`.
5. Export the existing finite normal constant `N` and conclude

```text
mass(Q'.P.cell)
  ≤ N * (Q'.P.R.c 0 * H¹(affineJointImage Q'.P.R.A ... (0,0))).
```

## Acceptance

- One `Q'` occurs everywhere.
- The exact `Q'.P.R.A`, input `hnonescape`, literal zero-fibre witness, and
  pair `(0,0)` occur in the cross-image.
- `N ≠ ⊤` is proved.
- No `sliceCharge` occurs in the conclusion or proof handoff.
- Focused Lean replay passes with only project-standard axioms.

## Scope

This is a one-cell theorem. It does not construct an `(i,k)` family, prove
pairwise disjointness, provide a uniform family constant, or prove coverage.
