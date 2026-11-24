# G1-2 compact ambient residual-gap bridge (2026-09-14)

Status: **proof-complete conditional atom; not instantiated for the current
NSR-S finite source head.**

## Exact formal result

`P2NSRSCompactAmbientResidualGap.lean` proves two reusable theorems for an
NSR-S residual `data.residual`, ambient head `H`, compact ambient set `C`, and
rectangle union `R`.

1. If `C` is compact, the residual is continuous, and

   ```text
   zeroFibre(data) intersect C subset interior(R),
   ```

   then there is `level > 0` such that

   ```text
   z in C \\ interior(R)  =>  level <= norm(residual(z)).
   ```

2. If additionally `H subset C`, then there is `level > 0` such that

   ```text
   H intersect {z | norm(residual(z)) < level} subset R.
   ```

The second conclusion is obtained by the existing exact open-near-level
criterion; the use of `interior(R)` is essential, since `interior(R) subset
R` converts the compact-complement bound into the criterion's omitted-head
bound.

## Proof audit

Let `D = C \\ interior(R)`. It is compact because `interior(R)` is open.
For `z in D`, zero residual would put `z` in `zeroFibre(data) intersect C`,
hence in `interior(R)`, contradicting membership in `D`. Thus the continuous
function `z |-> norm(residual(z))` is strictly positive on `D`. Mathlib's
`IsCompact.exists_forall_le'` supplies a uniform positive lower bound,
including the empty-`D` case. The second theorem applies
`inter_residualNearLevelSet_subset_iff_omitted_residual_lowerBound`.

The checked declarations have only:

```text
propext, Classical.choice, Quot.sound
```

No `sorryAx` occurs.

## Scope boundary

This does **not** produce `C`, prove `H subset C`, prove the interior-cover
condition, construct rectangles, establish Borel/finite-noise null
replacement, prove a relative coarea estimate, or close G1-2/G2-2. Existing
finite source heads are open source regions, and the current compact-core API
does not supply the three hypotheses above. Therefore this atom must remain a
conditional route, as identified by
`G1_2_AMBIENT_HEAD_FINITE_RECTANGLE_EXHAUSTION_AUDIT_20260914.md`.

## Verification

From the repository root:

```text
lake build Research.NoiseSelectedRectification.P2NSRSCompactAmbientResidualGap
lake env lean scripts/NSRTrustedBoundary.lean
```

Both commands exited zero on 2026-09-14. The second is the registered
transitive trusted-boundary replay, which checked 11179 VPSP declarations.
