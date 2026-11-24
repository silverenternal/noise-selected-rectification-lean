# Actual inverse residual normal Gram evidence

`P2ActualResidualNormalGram.lean` closes the connection between the actual
normal Gaussian map in `actualRectangleLimit` and the existing linear
forward/residual cancellation. Four new theorems are kernel checked.

`actualNormalMap data hclean x p` is the literal continuous linear map
`fderiv actualRawResidual p ∘ ContinuousLinearMap.inl`. Thus its application
to `v` is exactly the derivative on `(v,0)` appearing in the full rectangle
Gaussian, including the explicit raw-product to `WithLp 2` transport.

1. `actualNormalMap_eq_forward_comp_inverseNormal` derives the chain-rule
   identity `A_p = DF(z) ∘ L`, where `z=Xi(toLp p)` and
   `L=D Xi(toLp p) ∘ euclideanProductInl`. Differentiating the actual residual
   subtracts only the fixed target; no approximate residual is substituted.
2. `actualNormalMap_eq_forward_comp_frozenNormal` proves equality of maps
   with `DF|N_B ∘ frozenResidualNormalRightInverse B L`. Surjectivity of B is
   derived from the actual right-inverse identity. The difference between L
   and its Gram projection belongs to `ker B`; the actual kernel equality
   makes DF annihilate it. This removes the shear before taking normDet.
3. `normDet_actualNormalMap_eq_forward_over_residual` supplies the actual
   inverse chart's right-inverse identity from target membership, germ
   agreement, and C1, then obtains
   `normDet A_p = data.normalGram(z) / normalGramFactor(canonicalNormalRestriction B)`.
   The equality of the range-selected `data.normalGram` with the true
   derivative normal Gram explicitly uses
   `normalGramFactor_rankSelectedNormalRestriction_eq`; these differently
   codomained normal restrictions are not treated as definitionally equal.
4. `exists_owned_zeroSlice_actualNormalMap_gram` removes the pointwise
   geometric hypotheses from the public F-side entry. For a literal stratum
   point x, clean compatibility and local ownership derive a positive r.
   Every raw p with `toLp p ∈ ball p0 r` and `p.1=p0.fst` maps into the literal
   stratum and satisfies the actual Gram ratio. The proof intersects the
   existing owned C1 radius and frozen/forward kernel-equivalence radius.
   Agreement throughout the open C1 ball supplies the needed germ at each
   point; raw/euclidean chart agreement transports the kernel certificate.

Focused verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualResidualNormalGram.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P2ActualResidualNormalGram.olean
```

Exit 0. The exact final-source output is recorded in
`todo/G2_ACTUAL_RESIDUAL_NORMAL_GRAM_CHECK_20260913.log`. All four printed
theorems depend exactly on `propext`, `Classical.choice`, `Quot.sound`.
No new axioms, admitted proofs, integration edits or full builds were used.
The normal-path OLean was published with root authorization for the parallel
actual Gaussian integral node; its API is stable.

The final radius is derived by this theorem. Applying it to a previously
chosen DCT rectangle requires proving that rectangle's zero slice lies in
this neighbourhood, or using a common radius while proving that DCT. No
claim is made for an arbitrary existing rectangle radius. This node does
not compute the Gaussian integral, identify the nonlinear Hausdorff area
coefficient, or prove the countable physical tail bound.
