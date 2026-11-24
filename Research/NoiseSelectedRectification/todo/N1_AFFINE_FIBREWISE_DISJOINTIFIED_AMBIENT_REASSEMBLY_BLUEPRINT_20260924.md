# N1 affine fibrewise-disjointified ambient reassembly blueprint (2026-09-24)

Status: **static Lean implementation complete; focused replay deliberately
pending the shared serial build lane.**

## Problem

The existing local affine Gaussian theorem retains the correct same-index
`affineJointImage`, and
`N1AffineLiteralOneTimeAmbientReassembly20260924` can sum any pairwise
disjoint measurable physical-cell family satisfying those local bounds.
The missing connection is a concrete positive-thickness family.

Disjointifying the full ambient squares is invalid for this purpose: encoded
children over one old anchored centre have identical parent squares, so an
early child can remove a later child's whole normal cylinder.  The safe
operation is to disjointify only tangent bases in one fixed global affine
product coordinate and retain a common normal window.

## Lean target

For a pair-indexed measurable tangent-base family
`base : ℕ × ℕ → Set ℝ`:

1. encode `p` by `Nat.pair p.1 p.2` only while calling the existing
   `disjointifyCover`, and decode with `Nat.unpair`;
2. prove the resulting pair-indexed bases measurable and pairwise disjoint;
3. form `normalWindow ×ˢ ownedBase p` and pull it back through the literal
   `affineSheetGlobalProductCoordinate`;
4. prove physical measurability and pairwise disjointness;
5. prove the literal coordinate trace is exactly the coordinate cell and
   retain the registered raw/frozen global COV;
6. prove a parent local bound restricts monotonically to the same-index owned
   physical cell without changing `p`, `volume`, `physicalWeight`, `c p.1`,
   or `affineJointImage ... p`;
7. instantiate
   `lintegral_iUnion_affineCells_le_normalConstant_mul_intrinsicMeasure` on
   that exact family.

## Exact remaining producer

After this middleware, the one analytic producer still absent from the
current project is an **all-pair uniform local normal-tube family**:

```text
∀ p : ℕ × ℕ,
  ∫⁻ x in parentCell p, physicalWeight x ∂volume
    ≤ normalConstant *
      (c p.1 * H¹(affineJointImage A hnonescape hne p))
```

together with literal containment of the fibrewise-owned cell in
`parentCell p`.  The present compact-sandwich theorem supplies only one
`(0,0)` cell existentially.  It does not supply the family, one common normal
window, or one common finite normal constant.  This is a producer gap rather
than a summation or index-alignment gap.

## Promotion boundary

The resulting consumer proves a finite one-time intrinsic bound only after
the displayed local family is supplied.  It does not construct those local
charts, prove their common constant finite, establish canonical nonescape,
or normalize a posterior.

