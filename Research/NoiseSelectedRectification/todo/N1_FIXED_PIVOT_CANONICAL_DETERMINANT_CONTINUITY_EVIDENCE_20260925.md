# N1 fixed-pivot canonical determinant continuity evidence (2026-09-25)

Scope: second-stage N1/G2 only.  This evidence does not use or credit QTDS,
the rejected/transferred JMAA work, R4, or R7.

## Kernel-checked result

`N1FixedPivotCanonicalDeterminantContinuity20260925.lean` defines, on the
literal `normalPivotCell data.forward I`, the fixed finite Cramer transition
matrix

\[
 M_{ij}(x,z)=\sum_k (G_x^{-1})_{ik}
 \langle D F(x)n_k(x),D F(z)n_j(x)\rangle .
\]

The file proves:

1. every entry of `M` is jointly continuous in the centre `x` and evaluation
   point `z`;
2. `det M` is jointly continuous;
3. `M(x,x)=1`, hence `det M(x,x)=1`, matching the exact normalization of the
   existing canonical local-COV determinant;
4. on the literal intersection of one stratum and one pivot cell, the
   existing canonical determinant is jointly continuous once the single
   pointwise identity
   `canonicalLocalCOVDeterminant = det M` is proved.

The reduction retains the same `data.forward`, `alpha`, pivot index `I`,
centre, evaluation point, `localCOVCellDerivative`, and
`canonicalTargetToAmbient`.  It does not replace the canonical chart by an
auxiliary determinant.

## Algebraic atom closed downstream

The analytic continuity problem is closed on a fixed pivot cell.  The
formerly open statement

```lean
HasFixedPivotCanonicalDeterminantIdentification data hclean alpha I
```

is now proved unconditionally in
`N1FixedPivotCanonicalDeterminantIdentification20260925.lean`.  That module
formalizes the off-centre block determinant identity for

```text
(rank-selected product derivative at x)^(-1)
  ∘ (rank-selected product derivative at (x,z)).
```

In the normal/tangent splitting frozen at `x`, its tangent diagonal block is
the identity, its lower-left block is zero, and its normal diagonal block is
exactly `M(x,z)`.  The resulting determinant equality also discharges the
conditional continuity theorem on every literal stratum/pivot piece.  No
extra regularity, radius, measurability, or projection-continuity premise is
used.

## Verification

Executed from the repository root:

```bash
lake build \
  Research.NoiseSelectedRectification.N1FixedPivotCanonicalDeterminantContinuity20260925
```

The command succeeds after 2,971 jobs.  The printed trusted boundary for all
four principal
theorems is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` dependency.
