# N1 fixed-level area route: a blueprint for the remaining Hausdorff bridge

## Why this replaces an invalid shortcut

The ordinary coarea theorem integrates fibre measures over almost every
residual value.  NSR-S needs one specified target fibre and permits global
singularities away from its regular strata.  Therefore an a.e.-level coarea
formula cannot simply be evaluated at the target.  The correct local route is
instead a **fixed-level parametrisation**: on each already-owned compact
inverse product cell, restrict the inverse IFT chart to the zero residual
slice and apply the Euclidean area formula to that injective tangential map.

This is the route suggested by the standard proof architecture for coarea:
local bi-Lipschitz inverse coordinates reduce regular pieces to a projection,
then the area formula and Fubini perform the measure conversion.  It is also
consistent with the blueprint practice used by Tao-associated projects: make
the fixed-level replacement a separate dependency graph rather than hiding it
inside a statement named `coarea`.

## Exact input already available

- `P2NSRSInverseProductOwnership` provides one compact Borel product cell in
  the target of the actual inverse IFT chart, together with a literal
  identification of its zero normal slice with the chosen stratum.
- `P1RankSelectedInverseTubeDifferential` supplies a derived local Lipschitz
  bound for the inverse chart; no user-supplied metric constant is allowed.
- `P2NSRSNormalGramBase` gives the frame-free pointwise normal multiplier,
  and `P2NSRSPivotNormalScale` now gives a finite-pivot Borel representative
  of that field.
- `P2NSRSCanonicalCellDistortion` gives ambient square-COV distortion on
  arbitrarily sharp canonical cells.  It is not yet an intrinsic slice-area
  estimate.

## Atomic nodes (all must close before promotion)

1. **A1 — tangent-slice map — closed.** Define the actual map
   `tau(u) = chart.symm (targetCoordinate, u)` on a compact tangent cell.
   Prove it is Borel/Lipschitz/injective and lands in the owned literal
   stratum.  `P2NSRSFixedLevelSlice` now defines this actual map and proves
   `exists_compact_lipschitz_owned_inverseTangentSlice` directly from the
   existing inverse-product ownership cell.  Its output includes injectivity
   on the compact tangent cell, which is the structural premise for the
   fixed-level area formula.  The stronger
   `exists_owned_inverseTangentSlice_image_cell` identifies its image exactly
   with the literal stratum intersected with the corresponding inverse-chart
   product-cell image, and now proves that image Borel.  The latter is the
   concrete Lusin--Souslin input: the tangential domain is compact Borel and
   the actual slice is Lipschitz (hence continuous) and injective there.  This
   is a definition/ownership/measurability node, not an area claim.
2. **A2 — derivative-block identity and cellwise metric-Jacobian control —
   closed.** `P2NSRSFixedLevelSlice` now derives the Fréchet derivative of
   `tau` by composing the strict inverse-chart derivative with the frozen
   residual-coordinate insertion.  At its base it proves that this derivative
   sends every intrinsic tangent coordinate to the same ambient tangent vector
   and preserves its norm; the slice is also kernel-checked `C¹` at that base.
   It additionally has a strict derivative there, so its two-point secant
   remainder is little-o of tangent displacement on shrinking cells.  Lean
   now turns the isometric base block into the quantitative consequence that,
   for every `δ > 0`, the slice is `(1+δ)`-Lipschitz on some derived
   neighbourhood of that base.  This controls an upper area-formula density
   on shrinking cells, but does not by itself identify the tangential
   Jacobian or give the needed lower distortion bound.
   Its companion block theorem separates the inverse normal block from that
   literal tangent inclusion.  Thus there is no hidden base tangential factor,
   and the reciprocal normal orientation is explicit.
   The nonlinear tangential Gram/Jacobian is now retained explicitly on a
   whole compact slice: the actual rectangular field
   `sqrt(det((D tau)^* D tau))` has a positive continuous `(1±delta)` window
   on the same cell.  This completes the local A2 object.  Its area-formula
   use is a separate A3 step and may not replace the tangent factor by the
   ambient determinant or by `normalGram` alone.
3. **A3 — fixed-level area identity — closed at the analytic boundary.**
   `P2_N1_FIXED_SLICE_AREA_INSTANTIATION.md` instantiates Simon's injective
   Euclidean area formula for the exact compact tangent map and carries its
   conclusion to the project's Euclidean-Hausdorff convention.  Mathlib lacks
   this nonlinear theorem, so the equality remains an explicitly cited
   analytic result rather than a project-local Lean axiom.
4. **A4 — normal rescaling.** Combine A2 with the normal-coordinate Gaussian
   rescaling and prove the reciprocal normal Gram coefficient.  The error
   must be bounded by the live `closedGridDerivedIntrinsicGqIntegrand`.
5. **A5 — disjoint assembly.** Only after A1–A4 are available, sum the
   already-disjoint canonical cells and derive the common scalar/BL envelope
from a single intrinsic integrability statement.

The first non-formal A4 gap has now been reduced to an explicit analytic
comparison.  `P2NSRSResidualCoordinateComparison` proves, on each literal
stratum base,

\[
 \left|\|F(z)-y\|^2-\|DF(x)(z-x)\|^2\right|
 \le E_x(z)\bigl(2\|DF(x)(z-x)\|+E_x(z)\bigr),
\]

where (E_x(z)) is exactly the certified Taylor remainder
(K\|z-x\|^2).  The same file now turns this literal energy bound into the
two-sided pointwise kernel sandwich

\[
 e^{-E_x(z)/(2\varepsilon^2)}e^{-\|DF(x)(z-x)\|^2/(2\varepsilon^2)}
 \le e^{-\|F(z)-y\|^2/(2\varepsilon^2)}
 \le e^{E_x(z)/(2\varepsilon^2)}e^{-\|DF(x)(z-x)\|^2/(2\varepsilon^2)}.
\]

Thus the exponential step has one declared error term from the F-side
certificate; it cannot introduce a fresh likelihood proxy.  What remains is
to put this estimate into the actual normal coordinates, prove a small-noise
integrable likelihood-ratio bound, and dominate that bound by the existing
live (G_q) field.  In particular, this pointwise sandwich alone does not
justify dominated convergence: after the normal substitution its exponent
must be controlled uniformly on the same physical allocation.

One local normal-coordinate coercivity subnode is now also formalized, rather
than left as an intended consequence of nondegeneracy.  For a literal normal
vector `u` with norm strictly below the F-derived usable radius,
`residualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum` proves

\[
 \exp\!\left[-\frac{\|F(x+u)-y\|^2}{2\varepsilon^2}\right]
 \le
 \exp\!\left[-\frac{(\sigma_x\|u\|/2)^2}{2\varepsilon^2}\right],
 \qquad
 \sigma_x=(1+\|(DF(x)|_{N_x})^{-1}\|)^{-1}.
\]

The lower scale and the Taylor radius/remainder here are all derived from
`F`; no atlas-scale field is supplied.  This is the actual-likelihood local
dominator needed by A4, but not yet the cellwise change-of-variables or the
summable common envelope required for N2/N3.

The companion theorem
`rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum` makes
the normal substitution explicit.  For `u ↦ εu` inside that same strict
window it obtains the noise-free exponent

\[
 \exp\!\left[-\frac{\|F(x+\varepsilon u)-y\|^2}
                      {2\varepsilon^2}\right]
 \le \exp\!\left[-\frac{(\sigma_x\|u\|/2)^2}{2}\right].
\]

This is exactly the local rescaled DCT shape.  It still does not erase the
radius indicator, integrate over an unconstructed nonlinear tube, or claim a
uniform global envelope; those are the remaining A4/N2 work.

Finally, the quantifier order is checked rather than left implicit:
`exists_eventually_rescaledResidualGaussianKernel_le_normalScaleEnvelope_of_mem_stratum`
constructs, for every fixed normal coordinate `u`, a positive threshold
\(\varepsilon_0(u)\) such that the preceding rescaled bound holds for every
\(0<\varepsilon<\varepsilon_0(u)\).  This proves the pointwise eventual
membership needed by DCT; it deliberately does not exchange that
point-dependent threshold for a global one.

There is also the required compact-head strengthening:
`exists_uniform_rescaledResidualGaussianKernel_le_normalScaleEnvelope_on_normalBall`
constructs one \(\varepsilon_0(M)>0\) for every fixed normal ball
\(\|u\|\le M\).  Hence all of that compact normal head lies in the same
F-derived physical window at once.  This is the correct first half of a
noncompact DCT proof; the second half still requires the one intrinsic
\(G_q\)-controlled tail, not a new per-cell Gaussian series.

Before this domination step, the nonlinear-to-linear comparison itself is
now quantitative.  The checked theorem
`abs_rescaledResidualEnergy_sub_linearEnergy_le_certifiedTaylor_of_mem_stratum`
states that, at a literal stratum point,

\[
 \left|\frac{\|R(x+\varepsilon u)\|^2}{2\varepsilon^2}
       -\frac{\|D F_xu\|^2}{2}\right|
 \le K\|u\|^2\left(\varepsilon\|D F_xu\|
       +\frac{K\varepsilon^2\|u\|^2}{2}\right).
\]

The companion theorem
`abs_rescaledResidualEnergy_sub_linearEnergy_le_linear_on_normalBall`
then takes \(\|u\|\le M\) and \(0<\varepsilon\le1\), and bounds this by
\(\varepsilon C_{x,K,M}\), where the checked constant uses only
\(K\), \(M\), and \(\|DF_x\|\).  Thus the local energy error is genuinely
uniformly \(O(\varepsilon)\) on every bounded normal ball, rather than
merely pointwise small.  Combining this with the common compact-head
threshold above gives the local DCT part of A4.  It still does **not** create
a noncompact majorant or a physical cell Jacobian; those remain the N1/N2
global obligations.

## A2b: the required metric-cell split

The checked area-formula proof pattern separates two facts which are often
incorrectly conflated.  For a tolerance `0 < delta < 1`, a compact tangent
cell must eventually carry both:

1. **Uniform two-point remainder:**
   `||tau(u)-tau(v)-D tau(base)(u-v)|| <= delta ||u-v||` for every pair in the
   cell.  Together with the isometric base block this yields the *two-sided*
   `(1-delta)` / `(1+delta)` secant comparison.
2. **Pointwise tangential Jacobian comparison:** the metric Jacobian
   `sqrt(det((D tau)^* D tau))` must be controlled a.e. on the same cell.
   This is logically separate from secant control and is the term used by the
   area formula.

`P2NSRSFixedLevelSlice` has already closed the premise behind the first item:
the slice has a strict derivative with an isometric base tangent block, and a
derived `(1+delta)` Lipschitz germ.  The still-open implementation must turn
the strict little-o statement into one **compact Borel** two-point cell,
derive the lower secant inequality, and separately control the tangential
metric Jacobian.  It may not infer the second item from the first: a map can
preserve secants on a thin subset while collapsing an unseen ambient
direction.  Only after both items are available can A3 apply the injective
Euclidean area formula.

The generic extraction step is now independently kernel-checked in
`P2StrictDerivativeMetricCell`: every strict derivative yields one closed ball
on which the two-point remainder bound holds uniformly.  The NSR-S
specialisation `exists_closedBall_inverseTangentSlice_remainder` is also
kernel-checked, so the candidate secant cell is already compact and Borel.
`exists_compact_borel_inverseTangentSlice_metric_cell` now performs that
intersection and retains ownership, Lipschitz continuity, injectivity, and the
literal secant certificate on a single compact Borel cell.
`lower_secant_of_inverseTangentSlice_remainder` and
`upper_secant_of_inverseTangentSlice_remainder` close the two-sided metric
comparison on every such cell; for `0 < delta < 1` this is a genuine
bi-Lipschitz comparison.  The independent metric-Jacobian comparison remains
open; this distinction prevents the result being inflated into a completed
A2b cell.

The former pointwise regularity gap is now also closed without changing
charts: `contDiffAt_rankSelectedOrthogonalProductChart_symm_of_ambientDet_ne_zero`
turns a nonzero determinant of the actual ambientized source chart into `C¹`
regularity of that same inverse chart at the corresponding target point.
`exists_owned_c1_inverseProductBall` transports this fact through the true
chart inverse and local literal-stratum recognition, and
`exists_owned_c1_inverseTangentSlice_ball` restricts it to the fixed residual
slice.  Hence the remaining Jacobian node is genuinely about controlling the
pointwise **tangential** derivative/Gram field on a compact cell, rather than
about extending a base-point derivative away from its base.

The exact field is now named
`inverseTangentSliceMetricJacobian(u) = sqrt(det((D tau(u))^* D tau(u)))` via
Mathlib's rectangular `LinearMap.normDet`.  The formal base calibration is
`inverseTangentSliceMetricJacobian_base_eq_one`; it follows from the literal
linear isometry of the base tangent block.  The checked chain derives
continuity of the actual derivative and Gram fields on one literally owned
ball, then `exists_owned_closedBall_inverseTangentSliceMetricJacobian_window`
shrinks it to an arbitrary positive Jacobian tolerance.  Finally,
`exists_compact_borel_inverseTangentSlice_area_cell` intersects that window
with the independently obtained strict-remainder cell.  One compact Borel
cell therefore carries ownership, Lipschitz continuity, injectivity, the
two-point remainder, and the pointwise metric-Jacobian window simultaneously.
For `0 < delta < 1`, the derived
`exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell` further
places both `(1-delta)` and `(1+delta)` secant bounds on that *same* cell.
The window is also promoted to strict positivity and explicit
`1-delta < J_tau < 1+delta` bounds, so the area density cannot silently
vanish when the subsequent A3 theorem is instantiated.
Neither the ambient square determinant nor the residual normal Gram is used
as a substitute for this field.

This closes A2b's *local geometric package*.  It does **not** invoke an area
formula: A3 must still instantiate the Euclidean injective area theorem with
the project Hausdorff normalisation, and A4 must still combine its result with
the separately derived normal-rescaling analysis.  In particular, the local
window is not yet a posterior density theorem.

### A3′: kernel-checked area squeeze

The immediately usable replacement for an unformalized area equality is now
`exists_compact_borel_inverseTangentSlice_areaSqueeze_cell`. For every
`0 < delta < 1`, one and the same compact Borel owned cell carries

\[
  |J_\tau-1|<\delta,
  \qquad (1-\delta)|u-v|\le|\tau(u)-\tau(v)|\le(1+\delta)|u-v|,
\]

together with the corresponding two-sided **project-normalized** Hausdorff
mass sandwich. This is the correct atomic input for a `delta → 0` fixed-level
argument. It is not called an area formula: the missing theorem is precisely
the integration/exhaustion step that converts these local squeezes into the
exact Jacobian-weighted Hausdorff identity.

The package now also exports `ContinuousOn J_tau` on that exact compact cell.
This was not inferred from the pointwise window: it is obtained by first
shrinking a genuine `C¹` inverse-chart neighbourhood to a closed Jacobian
window, then intersecting that closed ball with the independently selected
bi-Lipschitz metric cell.  Therefore the subsequent area-formula integrand is
measurable on the very set on which injectivity and the two metric bounds are
used.

`P2NSRSFixedLevelHausdorffBounds` moreover turns that output into the two
literal analytic prerequisites that A3 will consume: the restricted
project-Hausdorff measure sees `ENNReal.ofReal J_tau` as AEMeasurable, and
`setLIntegral_inverseTangentSliceMetricJacobian_squeeze_of_window` proves

\[
 (1-\delta)\,\mu(K)\ \le\ \int_K J_\tau\,d\mu\ \le\
 (1+\delta)\,\mu(K).
\]

These are genuine integrals on the selected cell, not a heuristic passage
from secants to volume.  The still-missing equality is exactly the cited
injective area formula which identifies the middle integral with the image's
Hausdorff mass.

The first A3 subnode that does not require the missing nonlinear theorem is
now closed in `P2NSRSFixedLevelHausdorffBounds`.  Its
`euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz` theorem
transfers Mathlib's Lipschitz image bound from raw Hausdorff measure to the
project's Euclidean-normalized Hausdorff measure, with the scalar conversion
made explicit.  It yields a genuine finite-mass/dominance estimate for every
compact slice cell.  It is intentionally only an upper bound: it cannot be
used to infer the exact area density or reciprocal normal-Gram coefficient.

The complementary safe lower subnode is now closed as well.  The strict
lower secant inequality defines an inverse only on the actual slice image;
applying Mathlib's Lipschitz Hausdorff inequality to that restricted inverse
gives the raw-Hausdorff lower estimate with factor `(1-delta)^(-k)`.  Together
with the derived upper `(1+delta)^k` estimate, the theorem
`exists_compact_borel_inverseTangentSlice_twoSidedRawHausdorff_cell` produces
one literal compact Borel slice cell with a two-sided mass sandwich.  This is
not an exact area formula: the local metric-Jacobian window has deliberately
not been integrated or substituted for an equality.

The lower estimate is now also exported directly in the project's
Euclidean-normalized Hausdorff convention through
`euclideanHausdorffMeasure_domain_le_image_of_lower_secant` and its NSR-S
fixed-slice specialization.  The proof transports the normalization scalar
explicitly through the same restricted inverse; it neither chooses a new
measure nor upgrades the mass inequality to an area identity.  The historical
upper interface has now been generalized to take the same explicit Borel
instances, and
`exists_compact_borel_inverseTangentSlice_twoSidedEuclideanHausdorff_cell`
packages both sides on one literal compact cell.  This resolves the
normalization/interface issue without locally overriding instances; exact
metric-Jacobian integration is still the independent A3 gate.

The linear base-point part of A4 is also closed, separately from A3.  In
`P2NSRSNormalInverseVolume`, the inverse of the *actual rank-selected normal
derivative* has `normDet = normalGram⁻¹`; its Euclidean Hausdorff image
measure is consequently exactly `ofReal(normalGram⁻¹) * volume`.  This proves
the inverse orientation and its measure normalization without choosing a
frame or an ambient chart.  It does not rescale a nonlinear tube, identify the
distinguished fibre measure, or justify Fubini/DCT; those remain the strict A4
and A5 gates.

This split follows the local-linearisation route for Lipschitz area formulas:
its good pieces require both bi-Lipschitz/secant control and volumetric
Jacobian control.  The source is used here as a proof-design reference, not
as an imported Lean theorem or an excuse to add an axiom.

## Failure gates

- If A2 reveals an extra tangential Jacobian not represented by the proposed
  limiting density, the claimed `dH / J` law must be corrected before any
  posterior theorem is stated.
- If A3 cannot preserve the project Hausdorff convention, no constant may be
  silently absorbed into a probability normalizer.
- If A4 needs a fresh per-cell summable weight, NSR-S fails its declared
  F-side derivation criterion and must narrow rather than add an atlas
  hypothesis.

## Sources and formalization protocol

The source gate was rechecked against Leon Simon's original GMT lectures:
[§8, formulas (8.2)--(8.3), (8.5) (area formula)](https://maths.anu.edu.au/files/CMAProcVol3-Complete_1.pdf)
state the needed equality for an injective locally Lipschitz
`tau : R^k → R^d`, while [§10 (coarea formula)](https://maths.anu.edu.au/files/CMAProcVol3-Complete_1.pdf)
integrates slices over target values.  Thus A3 must cite/formalize the former
for the selected zero slice; it must not specialize the latter at a single
target value.  Federer's coarea/area framework remains the wider analytic
source boundary.  The A2b split is
cross-checked against a [local-linearisation proof of the Lipschitz area
formula](https://web.math.ucsb.edu/~kcraig/math/260R_S26/The_Area_Formula_for_Lipschitz_Maps_Notes.pdf):
its regular pieces separately require secant and Jacobian controls.  A modern
proof outline likewise factors regular pieces through local bi-Lipschitz
inverse coordinates and applies the area formula before Fubini; see the
[regular-piece proof outline](https://androma.org/theorems/3078).

Mathlib currently provides Hausdorff measures and ambient square
change-of-variables, but not this nonlinear fixed-level area identity.  The
work protocol remains blueprint-first: freeze A1–A5 in prose, formalize only
small independently checkable atoms, record the theorem-library boundary,
and run a trusted kernel build before promoting any node.  This follows the
[PFR blueprint workflow described by Tao](https://terrytao.wordpress.com/tag/blueprint/),
not a one-shot theorem declaration.
