# N1 Euclidean joint-Jacobian bridge

## Why this node exists

The original implicit-function target is Lean's ordinary product, whose norm is
the max norm.  It is adequate for topology, but it is not the Euclidean
product used by the Gaussian exponent or a metric Jacobian.  The live route is
therefore the transported coordinate

\[
  \Psi_x:E\longrightarrow L^2\bigl(\operatorname{ran} DF_x\times
  \ker D R_x\bigr),
\]

not the raw `Prod` chart.  `P2NSRSEuclideanProductCoordinate.lean` has already
proved its strict derivative and the normal--tangent Pythagorean identity;
`P2NSRSEuclideanProductOwnership.lean` has transported one compact, Borel,
Lipschitz, literally stratum-owned physical cell into that target.

## Atomic graph

* **J0 (closed):** establish the `WithLp 2` coordinate and transport chart
  ownership without identifying max-norm and Euclidean balls.
* **J1 (partially closed):** the base linear decomposition has the required
  orthogonal normal/tangent orientation: the tangent block is the identity
  and the normal inverse-volume factor is the reciprocal normal Gram.  The
  remaining statement is to factor the **full nonlinear joint chart**
  derivative in the transported Euclidean coordinate, rather than merely its
  base derivative.  `euclideanRankSelectedProductDerivativeEquiv_symm_apply_block`
  now records the entire base inverse block directly in `WithLp 2`:
  \[
    D\Xi_x(0)(q,k)=(DF_x|_{N_x})^{-1}q+k.
  \]
  Its kernel-checked Pythagorean refinement is
  \[
    \lVert D\Xi_x(0)(q,k)\rVert^2
      =\lVert(DF_x|_{N_x})^{-1}q\rVert^2+\lVert k\rVert^2.
  \]
  Thus the inverse normal block is the sole source of base metric distortion;
  the tangent coordinate is an actual orthogonal summand.
  `P2NSRSEuclideanNormalTangentAssembly` now packages this geometry as a
  surjective `WithLp 2` linear isometry from the derivative-defined
  normal--kernel product onto the ambient space, with unit `normDet` and the
  literal formula `(n,k) \mapsto n+k`.  This closes the ambient assembly
  factor and rules out a hidden volume coefficient from changing between the
  orthogonal sum and ambient coordinates.  What remains inside J1 is the
  **non-isometric product block** `((DF|_N)^{-1}, id)` and its `normDet`
  reduction to the already-proved inverse normal determinant; that finite
  The finite product-determinant lemma is now also closed.  The proof first
  closes the range codomain by an explicitly constructed same-dimension
  linear isometry, then identifies the resulting `WithLp` endomorphism as a
  conjugate of `((DF|_N) \times id)`.  Mathlib's `det_prodMap` and the
  isometry's unit `normDet` give
  \[
    \operatorname{normDet}(D\Phi_x)=J_x.
  \]
  This is a true Euclidean `WithLp 2` calculation, not a raw-product
  determinant substitution.
  The same module now proves the full *linear factorisation* of the actual
  Euclidean rank-selected derivative as

  \[
    D\Phi_x=
    \bigl(DF_x|_{N_x}\times \mathrm{id}_{\ker DF_x}\bigr)
      \circ \mathcal A_x^{-1},
  \]
  where `\mathcal A_x` is that unit-volume assembly (with the derivative
  kernel transported explicitly to the rank-selected residual kernel).  It
  further proves
  \[
    \operatorname{normDet}(D\Phi_x)
    =\operatorname{normDet}
      \bigl(DF_x|_{N_x}\times\mathrm{id}\bigr).
  \]
  Thus the base linear joint-volume node is closed; no chart,
  orthogonal-sum, tangent-typing, or product-determinant issue remains mixed
  into the next nonlinear J3 calculation.
  This prevents a raw-product coordinate from re-entering the subsequent
  determinant calculation.
* **J2 (closed local comparison):** the frozen-to-intrinsic normal factor is
  now handled without a moving frame.  `P2NSRSFrozenGramProjection` proves
  its same-point projector identity, its positive-cell reciprocal Gram
  window, and a common window on a finite head of the actual near-level
  allocation.  This controls normal rotation after finite refinement; it is
  not the missing joint-chart determinant identity.
* **J3 (partially closed; next Lean/analytic node):** the true tangent side
  is now explicit.  `P2NSRSFrozenSliceKernel` proves that a regular
  fixed-first-coordinate inverse slice has injective differential from the
  differentiated chart right-inverse, and that an injective slice
  differential whose range lies in the live `DF` kernel equals that kernel
  as soon as the already-derived local rank equality is supplied.  The
  radius-minimum construction now packages those facts on one literal owned
  ball.  Thus J3 cannot silently lose tangent directions.  What remains is to factor
  `D\Psi_x` pointwise through the orthogonal
  decomposition
  \(E=N_x\oplus^{\perp}\ker DR_x\), the normal equivalence
  \(DF_x|_{N_x}\), and the live tangent slice derivative.  The proof must
  retain the pointwise tangent metric Jacobian and the J2 rotation factor;
  it cannot freeze either one on a positive-size cell.
* **A3 (external analytic node):** on an injective compact fixed tangent
  slice, apply the injective area formula with the pointwise coefficient
  `normalGram (tau u)⁻¹`.  The coefficient must not be frozen at the base
  point on a positive-size cell.

## Exact external boundary

For A3 the human proof may use the injective Lipschitz area formula in
Leon Simon, *Lectures on Geometric Measure Theory*, Theorem 3.3, on the
verified compact slice.  This is deliberately not a use of a.e.-level coarea:
the posterior selects a distinguished fixed level.  Mathlib presently supplies
the needed square change-of-variables and linear Hausdorff scaling, but not the
general nonlinear fixed-level disintegration.  No axiom or placeholder may be
inserted to bridge that gap.

## Falsification gates

1. If J1 uses a raw product norm, stop: the claimed Euclidean determinant has
   the wrong metric.
2. If J3 obtains a determinant only after an arbitrary ambient equivalence,
   stop: the normal-Gram coefficient is then coordinate-dependent.
3. If A3 evaluates a coarea formula at a fixed level without an injective area
   formula or an independently proved level regularity theorem, stop.
4. If any proof replaces `normalGram (tau u)⁻¹` by its base value before a
   shrinking-cell limit, stop.

This is a blueprint node, not a declaration that the general nonlinear
Hausdorff/coarea theorem has been formalized.
