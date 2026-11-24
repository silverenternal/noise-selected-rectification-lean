# N1 fixed-pivot canonical determinant identification evidence (2026-09-25)

Scope: second-stage N1/G2 only.

The module
`N1FixedPivotCanonicalDeterminantIdentification20260925.lean` closes the
pointwise algebraic hypothesis isolated by
`N1FixedPivotCanonicalDeterminantContinuity20260925.lean`.

For a centre `x` in the literal `normalPivotCell f I` and an arbitrary
evaluation point `z`, it proves the following chain.

1. The actual canonical local-COV derivative is
   `A_x⁻¹ ∘ A_z`, where `A_x` is the existing rank-selected product
   derivative equivalence.
2. Conjugating by `A_x` gives the endomorphism `A_z ∘ A_x⁻¹` on the
   exact frozen derivative-range/kernel product.
3. In the product basis formed from the literal pivot derivative-image basis
   and an arbitrary tangent basis, this endomorphism is upper block
   triangular.  The lower-left block is zero and the tangent diagonal block
   is the identity.
4. Every entry of the normal diagonal block is the existing Cramer formula
   `fixedPivotNormalTransitionMatrix f I x z`.
5. `Matrix.det_fromBlocks_zero₂₁` therefore gives
   `canonicalLocalCOVDeterminant = det (fixedPivotNormalTransitionMatrix)`.

The final theorem is unconditional:

```lean
hasFixedPivotCanonicalDeterminantIdentification
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data) (alpha : ι)
  (I : Finset (Fin m)) :
  HasFixedPivotCanonicalDeterminantIdentification data hclean alpha I
```

It immediately discharges the earlier conditional continuity theorem and
proves `continuous_restrictedCanonicalLocalCOVDeterminant` on every fixed
stratum/pivot piece.

Focused verification:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1FixedPivotCanonicalDeterminantIdentification20260925.lean
```

Result: success.  The printed transitive axioms are exactly
`[propext, Classical.choice, Quot.sound]`; no `sorryAx` occurs.

The module is registered once in `lakefile.lean` and once in
`scripts/NSRTrustedBoundary.lean`.
