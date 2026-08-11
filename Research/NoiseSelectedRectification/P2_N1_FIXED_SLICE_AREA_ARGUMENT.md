# N1 A3: fixed-slice area argument and normal-coordinate coefficient

## Status and purpose

This is the **analytic proof node** that connects the already checked
NSR-S local geometry to the usual injective Euclidean area theorem.  It is
not a Lean declaration, a replacement for the area theorem, or a new atlas
assumption.  Mathlib currently lacks the required nonlinear Hausdorff area /
coarea theorem; the project-specific hypotheses below are nevertheless
kernel-checked.  The external analytic input is Simon, *Introduction to
Geometric Measure Theory*, Chapter 2, §3, Theorem 3.3 and its injective
consequence (area formula), used on a compact fixed-level cell.  Nicolaescu's
*The Co-Area Formula*, Theorem 2.1
and its local-coordinate proof provide an independent source for the
submersion coefficient: it is the reciprocal normal Jacobian multiplying the
induced fibre density.  This is deliberately not an a.e.-level application of
coarea.

### Metric convention is part of the theorem

The existing IFT chart has target `range × kernel` with Lean's default
max-norm product.  That chart remains the source of topology, ownership and
measurability, but its raw norm is not the Euclidean normal-product norm used
by Gaussian integration.  `P2NSRSEuclideanProductCoordinate` therefore
introduces the explicit `WithLp 2` transport.  It kernel-checks the
normal--tangent Pythagorean identity in that transported target.  Every
Jacobian, normal Gaussian integral and Fubini statement below refers to this
Euclidean transport; treating the raw max-norm chart as if it already had
that metric is invalid.  The transported nonlinear coordinate has the
strict derivative of the existing IFT coordinate, so this correction does not
add a caller-supplied regularity assumption.

## The one-cell calculation

Fix a literal stratum point \(x\), its canonical inverse chart, and the
compact tangential cell \(C\) produced by
`exists_compact_borel_inverseTangentSlice_areaSqueeze_cell`.  Let

\[
 \tau(u)=\operatorname{inverseTangentSlice}(u),\qquad
 J_\tau(u)=\sqrt{\det((D\tau(u))^*D\tau(u))}.
\]

The checked facts give: \(C\) is compact and Borel; \(\tau\) is Lipschitz
and injective on \(C\); \(\tau(C)\) is exactly the literal owned stratum
portion; and \(J_\tau\) is continuous and positive on \(C\).  Therefore
the injective area formula applies for every nonnegative Borel \(a\):

\[
 \int_{\tau(C)}a(z)\,d\mathcal H^k(z)
 =\int_C a(\tau(u))J_\tau(u)\,du. \tag{A3.1}
\]

Here the project convention for `euclideanHausdorffMeasure` is carried
explicitly through the conversion; it cannot be silently replaced by the raw
Hausdorff normalisation.  The Lean mass squeezes are an independent check
that this convention has not been reversed, but they are not substituted for
(A3.1).

Let \(A_x=DF_x|_{N_x}:N_x\to\operatorname{range}DF_x\).  In orthonormal
normal coordinates its determinant is

\[
 J_x=\sqrt{\det(A_x^*A_x)}=\operatorname{normalGram}(x)>0.
\]

The verified linear inverse-volume identity in
`P2NSRSNormalInverseVolume` fixes the direction: \(dw\) pulls back with
factor \(J_x^{-1}\), not \(J_x\).  At the **base point** of the joint inverse
chart, the verified Euclidean normal--tangent block identity identifies the
tangent block as the identity and isolates the genuine normal restriction.
Analytically, the resulting base block calculation is

\[
 \left|\det D\Psi_x(0,0)\right|
   =\frac{J_\tau(0)}{J_x}. \tag{A3.2}
\]

For a nontrivial tangential cell the required identity is the **pointwise**
version

\[
 \left|\det D\Psi_x(u,0)\right|
   =\frac{J_\tau(u)}{J(\tau(u))}. \tag{A3.2'}
\]

The pointwise linear component of (A3.2') is now kernel-checked.  More
precisely,
`normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent` in
`P2NSRSEuclideanInverseDifferential` proves, for every literal chart point,

\[
 \operatorname{normDet}D\Xi(q)
   =J(\Xi(q))^{-1}\operatorname{normDet}T_q.
\]

Here \(T_q\) is the live tangent equivalence, not a frozen tangent block.
The normal-rotation comparison after finite refinement is separately closed
in `P2NSRSFrozenGramProjection`.  Thus neither a reciprocal ambiguity nor an
untracked ambient-product coefficient remains in the joint derivative.
What still has to be supplied is the fixed-slice analytic identification of
\(\operatorname{normDet}T_q\) with the induced Hausdorff density in (A3.1).
It may not be replaced by freezing \(J_x\) across a positive-size cell: the
correct limit law has the varying field \(J(\tau(u))^{-1}\).  A reciprocal,
an ambient square determinant, or a secant constant would give the wrong
posterior density.

## Physical tube consequence

For a compact normal ball \(B_R\) and a bounded measurable test \(\varphi\),
using the closed joint derivative identity together with the injective
fixed-slice area formula, ordinary square COV and Fubini give locally

\[
 \int_{\Psi_x(C\times\varepsilon B_R)}
 \varphi(z)e^{-\|F(z)-y\|^2/(2\varepsilon^2)}\,dz
 =\varepsilon^q\!\int_C\!\int_{B_R}
 \varphi(\Psi_x(u,\varepsilon w))
 e^{-\|w\|^2/2+o(1)}
 \frac{J_\tau(u)}{J(\tau(u))}\,dw\,du+o(\varepsilon^q).
 \tag{A3.3}
\]

The `o(1)` is uniform on each fixed \(C\times B_R\): the normal Gaussian
envelope and its uniform compact-head threshold are proved in
`P2NSRSResidualCoordinateComparison`; the rescaled energy defect is
explicitly \(O(\varepsilon)\) there.  Substitute (A3.1) into (A3.3) to obtain
the cell limit

\[
 \varepsilon^{-q}N_{\varepsilon,C}(\varphi)
 \longrightarrow (2\pi)^{q/2}
 \int_{\tau(C)}\varphi(z)\frac{1}{J_z}\,d\mathcal H^k(z), \tag{A3.4}
\]

with the local normal Gram field (rather than an unproved constant-base
replacement) on the right.  The factor \((2\pi)^{q/2}\) assumes the present
unnormalised likelihood convention; it must be omitted if the Gaussian
normalisation is included in the finite-noise posterior.

## What remains after this node

1. Apply the injective fixed-slice area formula under the checked compact,
   injective-cell hypotheses and identify the live tangent `normDet` with the
   induced Hausdorff density, retaining the project measure normalisation.
2. Use the single intrinsic \(G_q\) integral to dominate the normal tails and
   the countable cell tails.  The compact-head result above is intentionally
   insufficient for this step.
3. Feed the resulting positive cell limit into
   `eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit`, then
   reuse the existing exact numerator/denominator allocation identities.

The three points are genuine mathematical dependencies.  No additional atlas,
summable sequence, posterior floor, or project-local coarea axiom is allowed.

## Source-verification note

The cited sources support different, noninterchangeable steps.  Simon Chapter
2, §3, Theorem 3.3 gives the injective area formula for the compact
parametrised slice.  The
submersion calculation in Nicolaescu 2.1 derives the ratio between ambient,
base, and induced-fibre volume densities, hence the reciprocal normal
Jacobian.  Neither source licenses evaluating an a.e.-level coarea statement
at the selected target without the chart and fixed-slice hypotheses above.
