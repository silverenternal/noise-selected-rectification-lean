# Live normal Gram continuity with a moving kernel

Status: **proved on the full-row-rank (submersion) locus**. No kernel equality
or assumed Gram continuity is needed. General rank-deficient strata and
nonlinear normal-tube/coarea assembly remain open.

Source: `P2SurjectiveNormalGramContinuity.lean`.
Blueprint: `todo/G2_SURJECTIVE_NORMAL_GRAM_CONTINUITY_BLUEPRINT_20260913.md`.
Log: `todo/G2_SURJECTIVE_NORMAL_GRAM_CONTINUITY_CHECK_20260913.log`.

## Exact mathematical bridge

For finite-dimensional real inner-product spaces and a surjective continuous
linear map `A : E →L[ℝ] F`, the module proves

```text
normalGramFactor (canonicalNormalRestriction A) = sqrt(det(A ∘ A.adjoint)).
```

The left side is the existing intrinsic volume factor on `ker(A)ᗮ`, not an
ambient determinant substituted by convention. The right side acts on the
fixed codomain `F`, so changing kernels cause no dependent-domain continuity
problem. All factors are derived from `A`.

The proof establishes equal-dimensional adjoint normDet invariance with
orthonormal bases and `LinearMap.toMatrix_adjoint`. It then proves the exact
operator identity `B ∘ B.adjoint = A ∘ A.adjoint` for the canonical normal
restriction `B`. The adjoint image is already in the normal space, so its
normal projection is itself. Surjectivity gives `dim(ker A)ᗮ = dim F`, and
the existing normDet square identity yields the displayed formula.

`continuousOn_normalGram_of_surjective` consequently handles any continuous
family `A : T → E →L[ℝ] F` on an arbitrary topological parameter space, with
surjectivity assumed only on the set being considered. The exported
`continuousOn_liveNormalGram_of_submersion` specializes this to `DF` for a
`ContDiff ℝ 1 f` map. It proves `ContinuousOn` of the actual
`normalGramFactor (submersionNormalRestriction f x)` wherever `DF` is
surjective. It does not assume equal kernels at different points.

## Verification and scope

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2SurjectiveNormalGramContinuity.lean
```

The focused check exits 0. Four transitive axiom inspections, including the
final continuity theorem, report only `propext`, `Classical.choice`, and
`Quot.sound`. `git diff --check` passes.

This is a general submersion result, rather than an example-specific
calculation. It replaces the stronger fixed-kernel prerequisite on this
locus. It does not cover a rank-deficient derivative: there, `det(A A*)` can
vanish while the intrinsic normal Gram is positive, so the formula cannot
be used unchanged. A fixed-rank range reduction, pivot-frame continuity, or
another varying-rank-safe representation is still needed for those strata.
No coarea, physical allocation, `G_q` budget, or posterior limit is inferred.
