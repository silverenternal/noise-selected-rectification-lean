# N1 A3: fixed-slice area argument and normal-coordinate coefficient

## Status and purpose

This is the **analytic proof node** that connects the already checked
NSR-S local geometry to the usual injective Euclidean area theorem.  It is
not a Lean declaration, a replacement for the area theorem, or a new atlas
assumption.  Mathlib currently lacks the required nonlinear Hausdorff area /
coarea theorem; the project-specific hypotheses below are nevertheless
kernel-checked.  The external analytic input is Simon, *Lectures on Geometric
Measure Theory*, Chapter 2, Theorem 3.3 (injective area formula), used on a
compact fixed-level cell.  Nicolaescu's *The Co-Area Formula*, Theorem 2.1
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

The two component calibrations entering (A3.2) are kernel-checked.  The
normal-rotation comparison needed after finite refinement is also closed in
`P2NSRSFrozenGramProjection`, but their composition into the full pointwise
joint `normDet` equality remains the live J3 node in
`P2_N1_EUCLIDEAN_JOINT_JACOBIAN_BLUEPRINT.md`; it must not be cited as already
formalized.  Proving the pointwise extension (A3.2') is the remaining
joint-chart determinant task.  It may not be
replaced by freezing \(J_x\) across a positive-size cell: the correct limit
law has the varying field \(J(\tau(u))^{-1}\).  A reciprocal, an ambient
square determinant, or a secant constant would give the wrong posterior
density.

`P2_N1_A4_TWO_SCALE_NORMAL_RESCALE_BLUEPRINT.md` fixes the necessary repair:
first obtain the frozen-coordinate identity, then compare it with the
intrinsic Gram factor only after finite-head tangential cell refinement.  It
must not be compressed into a pointwise equality at positive cell diameter.

## Physical tube consequence

For a compact normal ball \(B_R\) and a bounded measurable test \(\varphi\),
**once the joint inverse-chart determinant comparison in the next section is
established**, ordinary square COV and Fubini give locally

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

1. Prove the joint inverse-chart determinant comparison used in (A3.2) on
   every canonical physical product cell, with the same project Hausdorff
   normalisation.  The product witnesses already verify this calibration but
   do not prove it for arbitrary NSR-S charts.
2. Use the single intrinsic \(G_q\) integral to dominate the normal tails and
   the countable cell tails.  The compact-head result above is intentionally
   insufficient for this step.
3. Feed the resulting positive cell limit into
   `eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit`, then
   reuse the existing exact numerator/denominator allocation identities.

The three points are genuine mathematical dependencies.  No additional atlas,
summable sequence, posterior floor, or project-local coarea axiom is allowed.

## Source-verification note

The cited sources support different, noninterchangeable steps.  Simon 3.3
gives the injective area formula for the compact parametrised slice.  The
submersion calculation in Nicolaescu 2.1 derives the ratio between ambient,
base, and induced-fibre volume densities, hence the reciprocal normal
Jacobian.  Neither source licenses evaluating an a.e.-level coarea statement
at the selected target without the chart and fixed-slice hypotheses above.
