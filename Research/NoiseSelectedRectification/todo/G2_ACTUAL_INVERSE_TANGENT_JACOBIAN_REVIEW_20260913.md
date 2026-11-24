# Actual inverse tangent Jacobian semantic review

Reviewer: `g2_owner_multiplicity`. Read-only review of
`P2ActualInverseTangentJacobian.lean`, its inverse differential predecessor,
`P2LinearProductHaarNormDet.lean`, and Mathlib `LinearMap.normDet_codRestrict`.
Result: pass; no mathematical correction requested. Root owns compilation;
this review did not rerun checks or modify any Lean source.

## Actual tangent map and codomain restriction

`actualTangentMap p = D Xi(toLp p) ∘ euclideanProductInr` is exactly the
actual inverse derivative on the pure tangent coordinate, with the base
frozen residual kernel as domain and ambient Euclidean space as codomain.
At the same `q=toLp p`, `fderivLocalInverseTangentEquiv` is built by restricting
this very map to the live `B.ker`, then proving bijectivity from the genuine
two-sided inverse derivative identities. It is not a dimension-selected
replacement map. Its subtype value therefore has the same ambient value;
`hmem` follows from its membership proof and `hcod` is a literal map equality.

Mathlib's `normDet_codRestrict` keeps the domain fixed and uses the inherited
inner product on the codomain subspace. The inclusion of `B.ker` into the
ambient space is isometric and contributes unit metric Jacobian. Thus the
rectangular ambient normDet equals the normDet of the kernel-valued tangent
equivalence, with no missing dimension factor or inverse. The proof applies
exactly that theorem to the actual map; no full-output-rank assumption is
needed for the codomain restriction step.

The predecessor factorization gives
`J(D Xi)=J_B^(-1) * J(te)`. Substituting the codomain restriction identity and
commuting real multiplication yields `J(D Xi)=J_t/J_B`, the first theorem.
The same target, germ and C1 hypotheses justify the predecessor's right
inverse, surjectivity of B, tangent completeness, and unit-volume shear.

## Actual multiplier algebra

The multiplier is exactly
`abs(det D(Xi ∘ e)(e.symm(toLp p))) * priorDensity(Xi(toLp p))`.
The Haar predecessor identifies `h(eRaw)=J(e)^(-1)`, using the explicit
volume-preserving raw-product/WithLp conversion. Chain rule and the
equal-dimensional composition formula then cancel
`h(eRaw) * abs(det D(Xi ∘ e))` to `J(D Xi)`. The evaluation point is the
correct inverse image `e.symm(toLp p)`, so the chain rule evaluates `D Xi`
at `toLp p` itself.

Reassociating the product in
`haarFactor_mul_actualRawMultiplier_eq_tangent_density` preserves the actual
Gaussian density at `Xi(toLp p)`. Substitution of the first theorem gives
precisely `(J_t/J_B) * priorDensity`; the density is neither frozen at x nor
replaced by its upper bound. No additional determinant or noise factor is
introduced.

## Scope for subsequent use

This is a pointwise inverse-coordinate identity under target/germ/C1
certificates. The tangent image here is `ker B` for the frozen projected
residual at the live point. Identifying it with the true fibre tangent
requires the separately derived owned zero-slice kernel equality. Combining
this coefficient with the actual normal Gaussian integral will cancel J_B
and leave `J_t * priorDensity / data.normalGram`; interpreting the tangent
integral as literal stratum Hausdorff measure remains a nonlinear area
formula obligation. This module makes neither that claim nor a countable
tail assertion.
