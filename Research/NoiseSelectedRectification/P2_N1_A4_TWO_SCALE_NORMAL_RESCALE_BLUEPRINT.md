# N1 A4: two-scale normal rescaling on physical cells

## The obstruction that must not be hidden

An NSR-S inverse chart at a cell centre \(x\) freezes the derivative-range
projection at \(x\).  At another stratum point \(z\) in the same cell, the
normal Jacobian of that frozen projected residual need not be *equal* to the
intrinsic quantity \(J_F(z)=\texttt{data.normalGram}(z)\).  It may only be
close after the tangential cell is made small.

The variable product calibration
\[
 F(s,v)=a(s)v,\qquad a(s)>0,
\]
is the required falsification test.  Its full physical coordinate has
Jacobian \(a(s)\) at every offset, while the normal scale changes with \(s\).
Thus an argument that freezes the coefficient at a cell centre and later
identifies it with \(a(s)\) pointwise is false unless it includes an explicit
cell-oscillation limit.  `P2PositiveProductNormalChart` and
`P2NonperiodicSheetGeometry` are kernel-checked calibrations of this fact.

## Local statement to prove

Let \(C_i\) be an owned compact tangent cell with centre \(x_i\), and let
\(\Xi_i(r,u)\) be the inverse of its actual Euclidean rank-selected chart.
For the frozen residual coordinate \(r\) and tangential coordinate \(u\),
the standard finite-dimensional C\(^1\) change-of-variables theorem gives

\[
 \int_{\Xi_i(D_i)} \phi(z)\,dz
 =\int_{D_i}\phi(\Xi_i(r,u))
      |\det D\Xi_i(r,u)|\,dr\,du. \tag{A4.1}
\]

At \(r=r_i\), the A3 fixed-slice area formula identifies the tangential
factor.  The remaining differential identity is

\[
 |\det D\Xi_i(r_i,u)|
 =\frac{J_{\tau_i}(u)}{J_{i,\mathrm{frozen}}(u)}, \tag{A4.2}
\]

where \(J_{\tau_i}\) is the A3 metric Jacobian and
\(J_{i,\mathrm{frozen}}\) is the normal Jacobian of the **frozen**
projected residual.  A4 must then prove, on a sufficiently small cell,

\[
 \left|J_{i,\mathrm{frozen}}(u)/J_F(\tau_i(u))-1\right|<\delta. \tag{A4.3}
\]

Equation (A4.3), not an assertion that the two Jacobians are definitionally
equal, is the correct bridge from a frozen IFT coordinate to the intrinsic
normal-Gram density.

### Derivation of the joint identity

This part is a local C\(^1\) calculation, not a new coarea hypothesis.  At
\(q=(r_i,u)\), put \(z=\Xi_i(q)\), let \(R_i\) be the first (frozen
projected-residual) coordinate, and set
\[
 T_q=\ker DR_i(z),\qquad N_q=T_q^\perp.
\]
Differentiating \(R_i\circ\Xi_i(r,u)=r\) gives
\[
 DR_i(z)D_u\Xi_i=0,qquad DR_i(z)D_r\Xi_i=I.
\]
Hence \(D_u\Xi_i\) is the derivative of the fixed slice and has metric
Jacobian \(J_{\tau_i}(u)\).  Orthogonally projecting the second equation
onto \(N_q\) shows that the normal component of \(D_r\Xi_i\) is the inverse
of \(DR_i(z)|_{N_q}\).  The exterior-product volume of the two column blocks
therefore factors as
\[
 |\det D\Xi_i(q)|
   = J_{\tau_i}(u)\,
     \bigl[\sqrt{\det((DR_i|_{N_q})^*DR_i|_{N_q})}\bigr]^{-1},
\]
which is (A4.2).  The tangential and normal factors are not assumed
orthogonal as coordinate columns; the orthogonal projection is taken only in
the target ambient tangent decomposition.  This is exactly why the formula
uses the metric Jacobian rather than a naive block determinant.

For the formal track, `euclideanRankSelectedProductDerivative_normal_add_tangent_apply`
already checks the corresponding base normal/tangent block in the genuine
`WithLp 2` metric.  Formalising this pointwise exterior-product calculation
would strengthen J2, but is not a license to alter the analytic formula above
or to use Lean's raw max-norm product.

### Why rank stability is an F-side consequence here

The required local rank stability is not to be inserted as a new NSR-S
structure field.  On the owned inverse-chart image the local recognition
theorem gives the literal equality
\[
 \{F=\mathrm{target}\}=\{R_i=r_i\}.
\]
The right-hand side is a regular level set because the selected chart is a
local diffeomorphism.  Consequently, at every point \(z\) of this local
slice, a vector in \(\ker DR_i(z)\) is tangent to a C\(^1\) curve in the
slice.  Since \(F\) is constant along that curve,
\[
 \ker DR_i(z)\subseteq\ker DF(z).
\]
The reverse inclusion is immediate from
\(DR_i(z)=P_{x_i}DF(z)\).  Hence
\[
 \ker DR_i(z)=\ker DF(z),\qquad
 \operatorname{rank}DF(z)=\operatorname{rank}DR_i(z)=r_i. \tag{A4.4}
\]

This is the exact place where local *original*-fibre recognition matters.
Without it, a projected residual can have a larger level set and the first
inclusion fails; a projected coordinate alone is not enough.  Equation
(A4.4) identifies the normal dimensions and lets the continuity of the
C\(^1\) derivative, together with finite-dimensional Gram continuity, give
the finite-head estimate (A4.3).  The proof must retain the comparison
between `P_{x_i} ∘ DF(z)` and `DF(z)`; equality is obtained only at the limit
of shrinking cells, not at arbitrary \(z\).

The first half of this argument is now kernel-checked in
`P2NSRSFrozenSliceKernel`.  On every owned fixed-level tangent ball it proves

\[
  DF(\tau(u))\,D\tau(u)=0,
\]

by differentiating the locally literal identity \(F\circ\tau\equiv
\mathrm{target}\).  This establishes that the slice tangent block is inside
the true kernel without treating the frozen residual as the true residual.
Its pointwise companion records this as
\(D\tau(u)v\in\ker DF(\tau(u))\), so the later rank-nullity step can use a
direct kernel membership certificate rather than replaying a chain-rule
argument.

`P2NSRSFrozenSliceKernel` additionally verifies both derivative inverse
relations for the actual rank-selected chart wherever its ambientized
determinant is nonzero:

\[
  D\Gamma(\Gamma^{-1}q)D\Gamma^{-1}(q)=I,
  \qquad
  D\Gamma^{-1}(\Gamma z)D\Gamma(z)=I.
\]

Thus the remaining kernel-equality proof can legitimately express an
arbitrary vector in the frozen residual kernel through the tangent block of
the inverse chart.  What remains is to carry that representation through the
owned *fixed-level* slice; no statement here identifies normal factors merely
from invertibility of the full chart.

The complete local algebra for that final implication is also now checked:
`forward_apply_eq_zero_of_frozen_first_derivative_zero` combines (i) the two
inverse differential identities, (ii) a locally constant literal
fixed-level slice, and (iii) vanishing first frozen-coordinate derivative to
prove \(DF(z)w=0\).  Its concrete rank-selected-chart specialization keeps
the determinant, target membership, literal-fibre equality, and first-block
kernel condition all explicit.  The remaining task is therefore not a new
chain-rule argument.  NSR-S now materialises one derived ball carrying those
four facts simultaneously: `exists_owned_rankSelectedChart_firstKernel_subset_forwardKernel_ball` obtains target membership,
literal ownership, nonzero ambient determinant, and inverse `C¹` regularity
on the same ball.  The first derivative block of the chart is formally the
live derivative of the frozen range residual.  Combining the resulting
nontrivial inclusion with the fixed-projection direction proves, on that
same ball,

\[
  DR_x(z)w=0 \quad\Longleftrightarrow\quad DF(z)w=0.
\]

This closes the local kernel-equality/rank-stability atom without claiming a
positive-cell equality of Jacobian factors.  The remaining J2 theorem is the
quantitative finite-head comparison of the frozen and intrinsic normal Gram
factors under cell refinement; the kernel-level exterior-product form is a
useful strengthening, not a substitute for that comparison.

The rank statement is now literal as well:
`exists_owned_forward_finrank_range_eq_base_ball` combines the kernel equality
with chart-induced surjectivity of the frozen residual and finite-dimensional
rank--nullity to certify
\(\operatorname{rank} DF(z)=\operatorname{rank} DF(x)\) throughout a
possibly smaller owned ball.  Thus the fixed \(r\) in the minor route below
is an output of the F-side geometry, not a hidden regularity hypothesis.

**Formal sublemma package.**  The next J2 Lean file must establish, on a
named owned inverse product cell:

1. use the checked kernel equality to identify the corresponding normal
   subspaces and finite ranks;
2. derive a compact-cell modulus for the two normal Gram factors from continuity of
   `fderiv` and the fixed projection `P_{x_i}`.

The geometric kernel step is now a consequence of existing F-side local
recognition.  The Gram modulus is the only remaining quantitative refinement;
it must be derived on a finite head rather than supplied as a rank-stability
field.

### Fixed-rank minor route for the remaining Gram modulus

The live Borel pivot frame must **not** be promoted to a continuous frame:
its construction is deliberately measurable and no such conclusion follows.
Instead, let \(r\) be the now-certified local rank.  In fixed Euclidean
coordinates define

\[
  \mathcal J_r(A)^2 =
    \sum_{|I|=|J|=r} \det(A_{I,J})^2.
\]

For a rank-\(r\) linear map this is the square of the intrinsic normal Gram
factor, by the finite-dimensional Cauchy--Binet/exterior-power identity.  It
is a finite polynomial in the entries of \(A\), so both
\(\mathcal J_r(DF(z))\) and
\(\mathcal J_r(P_x DF(z))\) have a genuine compact-cell modulus directly
from continuity of \(DF\).  At the cell centre the two maps agree on the
selected range.  Thus a sufficiently fine finite head gives the required
relative comparison after the positive centre Gram is bounded away from zero.

This is preferable to a Moore--Penrose argument: continuity of the
pseudoinverse itself needs constant rank and would reintroduce a
moving-subspace interface.  The Lean target is therefore a fixed-index
`P2NSRSFixedRankMinorGram` package: (i) finite \(r\)-minor square-sum,
(ii) continuity from `ContDiff.continuous_fderiv`, (iii) its equality with
`normalGramFactor²` at certified rank \(r\), and (iv) a compact uniform
relative-error lemma.  The only nontrivial algebraic import is the
Cauchy--Binet identity; it must be proved or linked to a verified Mathlib
lemma, never assumed as a new NSR-S field.

The frozen side of this programme is already stronger than a blueprint.
`P2NSRSFrozenAdjointGram` defines on the fixed residual range

\[
  G_x(z)=\det\!\bigl(DR_x(z)DR_x(z)^*\bigr),
\]

and Lean proves both continuity of \(G_x\) and a positive-radius
\(|G_x(z)-G_x(x)|<\delta\) modulus for every \(\delta>0\).  This is a
fixed-codomain determinant, so it uses neither the Borel pivot frame nor a
pseudoinverse.  The remaining algebraic bridge is precisely to identify
\(G_x(z)\) with the square of the frozen normal Gram under the certified
surjectivity, and then compare that frozen Gram to the intrinsic one through
the fixed-\(r\)-minor identity above.

## Required two-scale order

For a bounded Lipschitz observable \(\varphi\), the proof must take limits in
the following order.

1. **Truncate by the single intrinsic budget.**  Choose a finite physical
   head whose complement has `G_q` mass below \(\eta\).  The same head is
   used for evidence and for \(\varphi\)-numerators.
2. **Refine the finite head geometrically.**  Shrink the finitely many
   owned cells until the continuity moduli of \(D F\), `normalGram`, the
   inverse-chart determinant, and the A3 tangential Jacobian make the error
   in (A4.3) at most \(\delta\).  No new summable cell weight is introduced.
3. **Take the small-noise limit at fixed finite refinement.**  Substitute
   \(r-r_i=\varepsilon w\) in (A4.1).  The checked bound
   `abs_rescaledResidualEnergy_sub_linearEnergy_le_linear_on_normalBall`
   gives uniform convergence on every normal ball; the checked normal
   Gaussian envelope controls the compact head.
4. **Remove the normal truncation and then the geometric refinement.**  The
   normal tails and physical-cell tails are dominated by the same promoted
   `closedGridDerivedIntrinsicGqIntegrand`; only after that may
   \(\delta\downarrow0\) and \(\eta\downarrow0\).

This order is essential.  Taking a countable sum before the finite-head
normalisation, or replacing step 2 by a pointwise identity, would introduce
exactly the hidden atlas weight forbidden by NSR-S.

## Lean and analytic division of labour

Already checked in Lean:

- Euclidean `WithLp 2` rank-selected coordinates and the normal/tangent
  Pythagorean block (`P2NSRSEuclideanProductCoordinate`);
- actual compact owned product/slice cells, their Borel structure and local
  C\(^1\) inverse field;
- fixed-slice tangential metric-Jacobian windows and the A3 area premises;
- the base reciprocal normal volume and the local rescaled Gaussian kernel
  comparison, including a uniform bounded-normal-ball threshold;
- the full variable-positive-product COV/Fubini calibration.

Still required for the general theorem:

1. a kernel-level pointwise version of the displayed local block calculation
   (optional for the paper proof, but the next J2 formalisation target);
2. an F-derived finite-head rank-stability and continuity refinement proving (A4.3), with no
   rank or determinant equality silently extrapolated from the centre;
3. a single-budget domination theorem that turns these finite-head identities
   into common evidence and bounded-Lipschitz numerator limits.

The first two are local differential geometry; the third belongs to N2.  No
generic coarea axiom or per-cell posterior bound is permitted to bridge them.

## Source route

Use the ordinary C\(^1\) change-of-variables theorem only on the compact
inverse-chart cell in (A4.1), and Simon's injective area formula only on its
fixed tangent slice.  Nicolaescu's coordinate proof of coarea provides the
orientation check: the fibre density uses the reciprocal normal Jacobian,
not the ambient square determinant.  This is a proof pattern, not a claim
that an a.e.-level coarea statement may be evaluated at the selected target.

The work protocol follows the public blueprint practice described by Tao:
first make the frozen-versus-intrinsic Jacobian failure mode explicit, then
close independently checkable local nodes, and only then promote the summed
posterior theorem.
