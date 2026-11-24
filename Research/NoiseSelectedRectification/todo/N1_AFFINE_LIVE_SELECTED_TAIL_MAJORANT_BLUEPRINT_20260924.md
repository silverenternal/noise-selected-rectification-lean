# N1 affine live-selected summable tail majorant: blueprint

## Literal-object audit

The one-cell sandwich is about an `AffineAlignedFirstNormalTubeCell P`.  Its
cell is an independently produced open square attached to label zero and
canonical child zero.  Its upper constant is obtained by maximizing the exact
live correction on the corresponding compact closed square.

The existing summable affine `G_q` route has a different countable object:

```text
affineTangentGaussianPhysicalPairCell qPhysical R A hnonescape hne p,
p : Nat × Nat.
```

Those cells are pairwise disjoint and their translated-raw masses are bounded
by `affineTranslatedRawPairBudget`; the total of that budget is finite by the
literal closed-grid intrinsic `G_q` theorem.

There is currently no theorem constructing a pair-indexed family of aligned
cells whose `P.cell` is equal to, or contained with raw-mass control in, the
corresponding `affineTangentGaussianPhysicalPairCell p`.  There is also no
single finite constant bounding the compact correction maxima for all pairs
and all `0 < epsilon < 1`.

## Strongest composable statement

The aligned physical density is definitionally independent of `P`:

```text
ofReal ((prior.normalizingConstant * gaussianWeight z) *
  residualGaussianLikelihood epsilon z).
```

For positive epsilon, the residual likelihood is between zero and one.
Therefore the exact total live COV equality bounds each live cell mass by the
Gaussian-prior density integrated on the same physical cell.  For any fixed
pairwise-disjoint measurable aligned-cell family, these cell budgets reassemble
once inside the globally integrable Gaussian density.  Their tsum is finite,
and the resulting finite-head live-tail estimate is uniform for
`0 < epsilon < 1`.  This route does not use a correction maximum, translated
raw mass, pair-owner identification, or intrinsic `G_q` budget.

## Secondary correction/intrinsic route

The middleware packages the existential one-cell upper sandwich as
`LiveSelectedCellUpperMajorant`, without changing any literal object.  For a
pair-indexed family it then assumes exactly:

1. one uniform `NNReal` bound on these chosen correction constants;
2. same-pair domination of each aligned raw-cell mass by the already budgeted
   translated-raw pair mass.

Under these two comparisons, the older route also gives

```text
liveMass(epsilon,p)
  <= correctionUpper(epsilon,p) * alignedRawMass(epsilon,p)
  <= C * affineTranslatedRawPairMass(epsilon,p)
  <= C * affineTranslatedRawPairBudget(p).
```

The last sequence has finite `ENNReal` tsum because the affine intrinsic
`G_q` budget already proves the unscaled budget finite.  The generic uniform
cell-budget API therefore gives one finite pair head whose complementary live
mass is below any positive `delta`, uniformly for `0 < epsilon < 1`.

## Remaining literal producer obstruction

Compactness only proves a finite maximum separately on each compact hull.  It
does not compare maxima on different hulls.  Summability of raw masses alone
does not imply summability of `correctionUpper_p * rawMass_p`.  The intrinsic
budget cannot be applied directly because its pair cells have not been
identified with the aligned squares.  Thus either the uniform correction
bound plus same-pair raw containment above, or a direct pointwise domination
of the weighted aligned mass by the intrinsic pair budget, is necessary for
this route.  The direct Gaussian theorem still requires a fixed
pairwise-disjoint family of aligned cells and the exact live total-COV premise
on every member.  The current one-cell producer does not construct that
countable disjoint family.
