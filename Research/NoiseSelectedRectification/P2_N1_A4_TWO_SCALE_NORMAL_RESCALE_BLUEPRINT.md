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

`P2_N1_A4_NORMAL_CANCELLATION_LEMMA.md` records the following indispensable
second half.  The normal Gaussian linearisation has metric determinant
\(J_F/J_{\rm frozen}\), so its reciprocal Gaussian integral cancels the
physical chart factor \(J_\tau/J_{\rm frozen}\) in (A4.2) exactly and leaves
\(J_\tau/J_F\).  A3 then converts that tangent-coordinate expression to
\(d\mathcal H/J_F\).  J2 remains necessary for uniform finite-head windows
and the single-\(G_q\) domination, but it is not a licence to set the two
normal Grams equal on a positive cell.

For the formal track, the former base block has been strengthened to the
pointwise theorem
`normDet_fderiv_localInverse_eq_inv_normalGram_mul_tangent` in the genuine
`WithLp 2` metric.  It factors the live inverse derivative through the actual
normal inverse, live tangent equivalence, and a unit-volume shear.  What it
does not do is turn the frozen residual normal Gram into the true `DF` normal
Gram on a positive-size cell; the finite-head comparison and the analytic
normal-rescaling argument above remain necessary.  In particular, no raw
max-norm product may re-enter the proof.

### Verified pointwise inverse-chart kernel

`P2NSRSEuclideanInverseRescaling` now verifies the other indispensable
fixed-base atom directly from the strict inverse supplied by the real IFT.
For a literal stratum point \(x\), its selected coordinate \(q_0\), and a
fixed Euclidean residual/tangent direction \(v\), Lean proves

\[
 \varepsilon^{-1}\operatorname{residual}
 \bigl(\Xi(q_0+\varepsilon v)\bigr)
 \longrightarrow DF(x)D\Xi(q_0)v,
\]

and consequently the exact rescaled Gaussian kernel converges to the
derivative-linearised Gaussian kernel. The proof first establishes
\(\Xi(q_0)=x\), then uses the literal stratum equality
\(F(x)=\mathrm{target}\); it does not replace the residual by a chart-local
proxy. This is intentionally pointwise. Compact-uniform convergence of the
live Jacobian/prior/test factor and the shared \(G_q\) envelope are still the
next analytic obligations, so this result alone does not license DCT on an
expanding or countable physical-cell family.

The unscaled trajectory \(\Xi(q_0+\varepsilon v)\to x\) and hence every
continuous physical weight along it are also formalized. Thus the same local
limit mechanism applies to the Gaussian-compatible prior, to the constant
one evidence test, and to bounded-Lipschitz observables; none is allowed to
use a separate frozen weight or a different local cell.

Finally, the live square-COV determinant has a named convergence theorem on
the corresponding ambient inverse path. It is combined with the weight and
literal residual kernel in
`tendsto_smallNoise_liveCOVIntegrandAlong_euclideanLocalInverse`. The result
is a pointwise limit of the complete local evidence/numerator integrand,
with no base-Jacobian substitution. It still cannot be integrated until the
existing compact DCT and the N2 one-\(G_q\) tail transfer are instantiated.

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
positive-cell equality of Jacobian factors.  The former J2 Gram-comparison
gap is now closed in `P2NSRSFrozenGramProjection`: it uses the explicit
fixed-codomain projector \(B^*(BB^*)^{-1}B\), not a moving normal frame.
On an actually owned slice cell Lean derives
\[
  0 < 1-\delta < J(P_{N_z}|_{N_x}) < 1+\delta,
  \qquad
  \frac{J_{\rm fixed}}{1+\delta}<J_{\rm live}
    <\frac{J_{\rm fixed}}{1-\delta}.
\]
The proof intersects the ambient projector-modulus ball, inverse-chart
transport ball, same-point projector ball, rank-stability ball, and positive
fixed-Gram ball.  It never identifies kernels at two distinct points.  A
finite selected head is then handled by the derived `Finset.inf'` of these
cell radii; tail control is not part of this step.

The rank statement is now literal as well:
`exists_owned_forward_finrank_range_eq_base_ball` combines the kernel equality
with chart-induced surjectivity of the frozen residual and finite-dimensional
rank--nullity to certify
\(\operatorname{rank} DF(z)=\operatorname{rank} DF(x)\) throughout a
possibly smaller owned ball.  Thus the fixed \(r\) in the minor route below
is an output of the F-side geometry, not a hidden regularity hypothesis.

**Checked J2 package.**  `P2NSRSFrozenGramProjection` now provides the
quantitative refinement on the named owned inverse-product cell:

1. `exists_owned_baseToLiveNormalGramFactor_two_sided_ball` derives the
   (1\pm\delta) window for the actual normal-space projection;
2. `exists_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball`
   converts that window, through the exact fixed/live factorisation, into the
   reciprocal normal-Gram comparison displayed above;
3. `exists_common_pos_radius_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball`
   takes the positive `Finset.inf'` of the *derived* radii for an actual finite
   selected family, retaining each cell's own stratum witness and coordinate
   equivalence.

Thus no rank-stability field, continuous normal frame, or supplementary atlas
radius has been introduced.  What is still needed for A4 is the bookkeeping
link from this finite selected family to the finite physical/`G_q` head used
by the posterior proof, followed by the analytic change-of-variables and
normal-tail assembly.

That bookkeeping interface is now checked as well.
`P2NSRSNearLevelFrozenGramInterface` exposes the canonical source index that
the existing near-level physical allocation already selected, together with
its literal stratum base and derivative-derived canonical ambientization.
For every supplied finite set of allocation indices,
`exists_common_pos_radius_nearLevelAllocation_head_liveNormalGramFactor`
specializes the preceding theorem to those very cells.  It does **not** choose
a finite head or infer a tail bound: the one-budget truncation that supplies
the head remains the N2 task.  This separation prevents a local radius proof
from being mistaken for a countable allocation or domination theorem.

The allocation-to-chart ownership is now explicit rather than implicit:
`nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex` proves that
disjointifying a near-level source removes only overlap.  Each resulting
physical Borel cell remains in precisely the canonical source whose centre is
used by the finite-head Gram comparison.  This establishes the required
geometric provenance link; it is still not an area formula or a mass bound.
Its zero-level ownership is now explicit too:
`forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell`
identifies the zero slice of that physical cell with the source's literal
stratum label.  Thus any later cell-to-stratum mass estimate has one fixed
label to discharge, while no off-fibre point is incorrectly called a stratum
point.

Finally, `zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice` turns
this into a single countable labelled zero-fibre decomposition.  It reuses the
promoted N2 cells and their existing near-level coverage, so there is no
second zero-fibre cover.  This is the exact bookkeeping interface for a
future coarea proof to group physical slice integrals by literal stratum;
the absent inequality is still a *mass* transfer, not an ownership issue.
The named `nearLevelCanonicalAllocatedStratumSlice` family is also pairwise
disjoint, inherited directly from the promoted physical allocation.  Thus its
future series expansion cannot double-count a point even when different cells
carry the same literal stratum label.
`measurableSet_nearLevelCanonicalAllocatedStratumSlice` supplies the matching
Borel certificate from the already-measurable physical cell and literal
stratum.  The partition is therefore ready to be the domain of a future
area/coarea mass calculation; that calculation still has to prove its density
and its one-budget domination.

For any caller-supplied finite allocation head, the named
`nearLevelCanonicalAllocatedStratumHead` is now a Borel subset of the literal
zero fibre.  This is the exact finite domain on which the common Gram radius
and a compact normal-coordinate calculation may later meet.  It deliberately
does not select the head: that selection must still be earned from the single
intrinsic budget in N2.

### Fixed-rank minor route (historical alternative)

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

This would be preferable to a Moore--Penrose argument if a future extension
needs a coordinate-minor presentation: continuity of the pseudoinverse itself
needs constant rank and would reintroduce a moving-subspace interface.  It is
**not** a remaining J2 obligation: the fixed-codomain projector route above
already provides the required owned-cell and finite-head comparison.  Any
future `P2NSRSFixedRankMinorGram` package must therefore earn its place by
supporting an additional global coarea/Hausdorff statement, rather than
duplicating the closed local estimate.

The frozen side of this programme is already stronger than a blueprint.
`P2NSRSFrozenAdjointGram` defines on the fixed residual range

\[
  G_x(z)=\det\!\bigl(DR_x(z)DR_x(z)^*\bigr),
\]

and Lean proves both continuity of \(G_x\) and a positive-radius
\(|G_x(z)-G_x(x)|<\delta\) modulus for every \(\delta>0\).  This fixed-codomain
calculation is retained as an independently useful calibration, but the live
comparison now uses the checked projector factorisation rather than an
unproved determinant-to-normal-Gram bridge.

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
   gives a uniform \(O(\varepsilon)\) energy error on every normal ball.
   Its fixed-coordinate consequences
   `tendsto_rescaledResidualEnergy_to_linearEnergy_of_mem_stratum` and
   `tendsto_rescaledResidualGaussianKernel_to_linearGaussian_of_mem_stratum`
   now prove convergence of the *actual* nonlinear energy and likelihood to
   their derivative-normal counterparts.  The kernel-checked theorem
   `P2NSRSNormalGaussianIntegrability.integrable_normalScaleEnvelope_euclideanHausdorff_of_mem_stratum`
   now transports this envelope through an orthonormal normal-coordinate
   isometry and proves intrinsic Euclidean-Hausdorff integrability.  Before
   calling DCT on a physical cell, the remaining task is to transport that
   normal measure through the actual inverse chart with its joint Jacobian.
   The companion compact-head lemma
   `integrableOn_realGaussian_norm_mul_continuous` already preserves this
   integrability under any continuous local prior/Jacobian multiplier; the
   missing input is the actual chart-level multiplier and COV equality, not
   a second normal-tail estimate.
   This does not replace the physical area formula or control a noncompact
   normal tail.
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

### Euclidean inverse-germ coherence (new closed base node)

`P2NSRSEuclideanProductCoordinate` now defines
`euclideanRankSelectedProductCoordinateLocalInverse` directly through the
strict inverse theorem for the Euclidean residual/tangent coordinate. Its
strict derivative at the selected coordinate is the inverse of
`euclideanRankSelectedProductDerivativeEquiv`. Consequently
`P2NSRSBaseJointVolume` proves the full base metric identity

\[
  \operatorname{normDet}D\Xi_{\mathrm{Euc}}(0)
  = J_F(x)^{-1}.
\]

This is more than a restatement of the normal-block calculation: it certifies
that the inverse germ and Gaussian coordinates use one `WithLp 2` metric.
`eventuallyEq_euclideanLocalInverse_euclideanChart_symm` additionally proves
that this strict inverse and the existing literal-ownership chart inverse are
the same germ. It also exposed an important Lean boundary. The existing
`OpenPartialHomeomorph` transports literal source/target ownership through
the product topology; that topology is equivalent to the L2 topology but is
not definitionally the same Fréchet structure. Therefore one may not derive
the Euclidean inverse derivative merely by rewriting the topological chart
inverse. The germ comparison is now closed; the remaining first A4 step is to
select a compatible compact owned physical domain/image for that germ. That
selection is now also closed: `exists_owned_euclideanLocalInverseBall` uses
the `WithLp` coordinate distance bounds to keep a Euclidean ball inside the
literal raw owner region, and
`exists_compact_borel_owned_euclideanLocalInverseCell` takes a strict
half-radius closure. The stronger
`exists_compact_borel_lipschitz_owned_euclideanLocalInverseCell` intersects
this cell with the existing inverse-Lipschitz product subcell, so COV now has
one compact Borel physical domain in the correct L2 metric, with literal
ownership and a genuine inverse-Lipschitz bound. The next step is the actual
nonlinear COV/area equality on that domain. That analytic bridge must be
proved, not erased with a typeclass simplification.

`P2NSRSEuclideanInverseRegularity` now closes the remaining same-cell
regularity alignment.  It transports the original inverse chart's pointwise
`C¹` statement through the actual linear `WithLp.ofLp` equivalence, then
intersects its owned C¹ ball with the existing compact inverse-Lipschitz cell.
The theorem
`exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell` therefore
provides one compact Borel Euclidean cell on which the strict Euclidean local
inverse is simultaneously Lipschitz, pointwise C¹, equal to the literal IFT
inverse, target-valid, and exactly stratum-owned on the frozen normal slice.
This removes the final local-domain mismatch before the nonlinear joint
change-of-variables/area calculation.  It does not assert that calculation:
the remaining obstruction is normal/Hausdorff disintegration, not an implicit
max-norm-to-L² substitution.

`P2NSRSEuclideanInverseCOV` then applies Mathlib's ordinary square COV on
this cell in the only type-correct form: it pulls the `WithLp 2` cell back
through the actual base Euclidean rank-selected derivative equivalence and
changes variables through `Xi ∘ DΦ_x`.  This gives a literal ambient-volume
identity with the full Jacobian `|det D(Xi ∘ DΦ_x)|`; no arbitrary ambient
equivalence, raw-product determinant, or invisible normal-volume factor is
used.  Its exported compact-cell theorem fixes the canonical Borel structures
of the finite-dimensional range/kernel subspaces, so a caller cannot silently
swap in an unrelated measurable structure while invoking Euclidean volume.
The formula is a completed COV node, but it is intentionally **not**
called the selected-fibre formula.  The remaining A3/A4 task is to pass from
this ambient formula to the fixed normal slice and identify the resulting
pointwise coefficient with `dH / J_F`.

Still required for the general theorem:

1. derive the fixed-normal-slice area identity from the completed ambient COV
   node and Simon's injective area formula, retaining the live tangent
   Jacobian and the J2 normal-Gram comparison;
2. connect the checked finite selected-head theorem to the *actual* finite
   physical/`G_q` head chosen by the one-budget truncation; this is an
   interface and measure-bookkeeping step, not a second local Jacobian proof;
3. formalise the pointwise exterior-product calculation in (A4.2) if it is
   needed to replace the analytic change-of-variables citation; this is a
   strengthening, not a prerequisite for the closed J2 comparison;
4. prove the single-budget domination theorem that turns finite-head
   identities into common evidence and bounded-Lipschitz numerator limits.

The first two are A4/N1 geometry and bookkeeping, the third is an optional
local differential-geometry strengthening, and the fourth belongs to N2. No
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
