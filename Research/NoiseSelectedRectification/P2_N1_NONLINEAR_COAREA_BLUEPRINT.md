# N1 nonlinear coarea bridge: proof blueprint before a Lean declaration

## Target statement

For every canonical NSR-S cell centre `x` and its selected COV source ball,
the inverse of the rank-selected product chart restricts the zero normal slice
to the literal stratum.  Its tangential image carries the corresponding
Euclidean Hausdorff measure, while its normal derivative contributes exactly
the reciprocal of `data.normalGram x`.  A cellwise nonlinear area/coarea
formula must then replace the square ambient determinant by
`tangentDensity / data.normalGram`.

The statement is intentionally local first.  It must not presume the final
countable tail estimate, posterior, or a summable atlas.  The countable,
disjoint sources already exist in `P2NSRSCanonicalCellCover.lean` and are the
only cells that the global step may consume.

## Required derivation chain

1. Restrict the actual rank-selected `OpenPartialHomeomorph` inverse to a
   product neighbourhood of the base coordinate.  Prove its map is locally
   Lipschitz and its image is Borel.  This comes from the existing `C²`
   compatibility predicate and the selected COV source; it may not be stored
   as a new skeleton field.  The direct-chart half is now closed in Lean:
   `exists_compact_lipschitz_subcell_of_source_subset` shrinks every selected
   open source ball to a compact convex closed subcell, still inside the chart
   source, on which the actual chart has a derived `LipschitzOnWith` bound.
   `P1RankSelectedInverseTubeDifferential` now proves the matching Lipschitz
   germ of the actual rank-selected chart inverse and shrinks it to an open
   ball contained in the chart's literal target.  The product-metric identity
   now turns that target ball into the equal-radius range×kernel product ball,
   and a radius-half compact product subcell inherits chart validity and the
   same Lipschitz bound.  What remains is the nonlinear Hausdorff
   coarea/disintegration step, not a local metric or chart-validity
   assumption.
2. Prove that the zero normal slice is precisely the literal stratum on that
   source using the already-derived direct ownership equivalence.  This is the
   point at which arbitrary measurable fibre refinements are excluded.  The
   closed-subcell version is now formal: on every closed ball contained in a
   canonical owner source, `stratum alpha` equals the closed level set
   `forward⁻¹({target})` after intersection, hence is closed/Borel there.
   `P2NSRSInverseProductOwnership` now gives the complementary inverse-chart
   form: a literal range×kernel product ball lies in the chart target and its
   inverse maps the zero normal slice exactly to `stratum alpha`.  Its
   `exists_compact_lipschitz_owned_inverseProductSubcell` theorem intersects
   this ownership ball with the independently derived inverse-Lipschitz
   product ball.  The resulting *single* closed product subcell is compact,
   Borel, chart-valid, inverse-Lipschitz, and literally stratum-owned.  Thus
   the eventual coarea invocation no longer needs to reconcile two local
   domains; only the Hausdorff disintegration theorem remains open.
3. Apply a **nonlinear Euclidean area/coarea theorem** to the inverse product
   map, with the target coordinate as the normal variable.  The normal block
   at zero is the derivative restriction used in
   `P2NSRSNormalGramBase.lean`; therefore its linear Hausdorff multiplier is
   exactly `data.normalGram`, not the determinant of the ambientized chart.
   The previously separate measurability prerequisite is now closed:
   `P2NSRSPivotNormalScale` promotes every live fixed pivot frame to an
   orthonormal basis of the intrinsic normal space and proves
   `normalGram² = det(pivotDerivativeGram)` on that cell.  Its finite Borel
   pivot-partition sum is globally equal to the intrinsic square, hence the
   nonnegative square root proves the live `normalGram` denominator Borel.
   This identifies a scalar field only; it neither chooses a variable-rank
   pseudoinverse nor supplies the missing nonlinear Hausdorff formula.
   The companion base-point inverse calibration is now kernel checked:
   `P2NSRSNormalInverseVolume` proves that the inverse of the actual
   rank-selected normal linear equivalence has determinant and Euclidean
   Hausdorff multiplier exactly `normalGram⁻¹`.  This removes a possible
   orientation ambiguity at a base point, but is not nonlinear rescaling and
   cannot be promoted to a tube formula without the remaining hypotheses.
4. Before comparing any physical likelihood integral with (G_q), identify
   the actual ambient prior.  The exact allocation reassembly is valid for
   every probability prior, but the displayed intrinsic field contains
   \(\exp(-\lVert x\rVert^2/2)\).  Therefore the local posterior theorem
   must instantiate a positive normalized Gaussian density (or prove an
   explicit density domination).  `P2NSRSGaussianPriorCompatibility` proves
   the required `withDensity` identity for the same literal evidence cell and
   bounded-observable numerator; it is not permissible to infer this from
   probability alone.
5. Use continuity of the derivative plus the selected radius to turn the
   base identity into a cellwise distortion bound.  The bound must be stated
   in terms of the one promoted `closedGridDerivedIntrinsicGqIntegrand`; a fresh cell-weight or summable
   envelope is forbidden.  The ambient COV half of this step is now
   quantitative: `P2NSRSCanonicalCellDistortion` proves
   `||det Dchart|⁻¹ - 1| < delta / (1-delta)` on every selected sharp cell.
   The remaining work is to transfer this error to the intrinsic
   Hausdorff/coarea density and dominate it by the promoted `G_q`.
6. Only after steps 1--5 may the disjoint cells be assembled.  `N2` alone
   proves that the resulting countable distortion is integrable and controls
   physical tails.

## Completed nonlinear calibration: variable positive product scale

The product residual \(F(s,v)=a(s)v\), with \(a(s)>0\), is now a fully
kernel-checked calibration of the coefficient required in step 3.  In
`P2PositiveProductNormalChart`, the global coordinate
\((s,v)\mapsto(s,a(s)v)\) is differentiated without freezing the sheet:
its lower-left entry is \(v a'(s)\), but the exact two-dimensional
determinant is still \(a(s)\) at every normal offset.  Lean then proves that
this multiplier is exactly the normal Gram factor of the literal normal
derivative.  Thus the reciprocal-Gram orientation is not an artefact of a
zero-slice calculation in this nonconstant-scale class.

This is deliberately a calibration, not an invocation of a general coarea
theorem: it supplies one globally invertible product model and leaves the
countable nonlinear NSR-S disintegration and the common `G_q` assembly open.
`P2NonperiodicSheetGeometry` instantiates it on the actual noncompact
residual \(F(s,v)=(1+s^2)v\), so this is also a checked calibration of the
named positive NSR-S one-sheet witness rather than a detached example.

## External theorem and Lean boundary

The exact source-to-Lean hypotheses and the three formalization layers are
frozen in `P2_N1_COAREA_INSTANTIATION_LEDGER.md`; it is the controlling
ledger for this bridge.

The fixed-target refinement is now separately frozen in
`P2_N1_FIXED_LEVEL_AREA_BLUEPRINT.md`.  It replaces the invalid inference
from an a.e.-level coarea formula to the distinguished target by an inverse
product-slice area route with five atomic gates.  This is the only permitted
route to a literal fixed-level Hausdorff statement unless a source-verified
fixed-level theorem is independently instantiated.

The normal-rescaling continuation is separately frozen in
`P2_N1_A4_TWO_SCALE_NORMAL_RESCALE_BLUEPRINT.md`.  It makes the
frozen-versus-intrinsic normal-Jacobian comparison a named two-scale node;
no positive-size cell may identify those two quantities pointwise.

Its A1 entry is now kernel-checked in `P2NSRSFixedLevelSlice`: the real
inverse rank-selected IFT chart, with the range residual frozen at its base
value, restricts on a derived compact Borel tangent ball to a Lipschitz map
whose values belong to the literal owned stratum.  Its exact image is now also
proved Borel by the concrete Lusin--Souslin route (compact Borel domain plus
continuous injective slice), rather than assumed as a measure-theoretic
premise.  Its A2 entry now also has a strict derivative, providing an explicit
two-point secant-error certificate on shrinking tangent cells rather than only
a one-point derivative; the isometric base block correspondingly yields a
derived `(1+δ)` Lipschitz germ for every positive `δ`.  The tangential Gram
calculation is now separately closed: the actual rectangular field
`sqrt(det((D tau)^* D tau))` is calibrated to one at the base, proved
continuous on a literally owned ball, and intersected with the
strict-remainder cell.  For `0 < δ < 1`, one compact Borel cell therefore
carries the true area-density window and both secant bounds.  Its base
differential block is kernel-checked as the inverse product derivative
composed with tangent inclusion, while the companion block theorem separates
the true inverse normal block from that inclusion.  A1/A2 intentionally do
not call this map a Hausdorff parametrisation before its cellwise area formula
is established.

The analytic input is Federer's Euclidean coarea formula (GMT, Theorem 3.2.22) for a
Lipschitz map, whose fibre side uses Hausdorff measure and the appropriate
Jacobian.  It is not the square change-of-variables theorem.  The Mathlib
source currently used here provides the latter and basic Hausdorff measures,
but not a nonlinear coarea-disintegration theorem with these hypotheses.
Accordingly, no theorem may be declared as a completed NSR-S coarea result
until this bridge is proved or an upstream, source-verified Mathlib theorem is
available and instantiated with the above objects.

One safe fragment has now been extracted in
`P2NSRSFixedLevelHausdorffBounds`: Mathlib's Lipschitz Hausdorff image
inequality yields a Euclidean-normalized upper mass bound for the actual
fixed-level slice on any certified compact cell.  This contributes the finite
local-mass half of later domination arguments, but it remains only an
inequality and is never used as an ersatz `dH / J` formula.

The same module now also derives a raw-Hausdorff lower estimate by applying
the image inequality to the genuine inverse selected only on the injective
slice image.  On the A2b cell the lower and upper secant estimates give a
single-cell two-sided mass sandwich.  This eliminates local mass collapse but
does not identify a Jacobian density, perform a normal rescaling, or permit
the countable/pseudo-Fubini assembly.

## Parallel ambient-posterior route (not a substitute for coarea)

There is a narrower route that can advance the **ambient finite-noise
posterior** before the final Hausdorff identification is available.  On every
canonical cell the actual rank-selected chart is a square measurable
embedding with an ambient change-of-variables formula, while the inverse side
has a compact range--kernel product subcell.  A valid proof may therefore:

1. pull the genuine ambient likelihood back through this one square chart;
2. first use `P2NSRSGaussianPriorCompatibility` to express the actual prior
   as the Gaussian-weighted volume integral required by the declared
   intrinsic budget;
3. use the frozen derivative-range coordinate as the normal variable;
4. control the difference between the literal residual and its linear normal
   coordinate by the already-derived closed-grid Taylor remainder; and
5. apply product Fubini and dominated convergence with the **same** promoted
   `G_q` majorant on the countable allocation.

This route is permitted to construct ambient evidence and bounded-Lipschitz
limits, provided all four named steps are actually proved.  It does **not**
by itself identify the limiting tangential coordinate law with
`dH / normalGram` on the nonlinear literal stratum.  The nonlinear
area/coarea node remains mandatory for the advertised normal-Gram/Hausdorff
mixture, so a successful ambient route advances N3 but cannot close N1 or
weaken the final claim.  Its falsification gate is equally explicit: if the
residual-coordinate Taylor comparison needs a fresh cellwise summable
coefficient, or if the pulled-back COV Jacobian cannot be bounded by the
promoted `G_q`, this route must be abandoned rather than add a new envelope.

The Borel entry condition for this route is now also explicit and checked:
`P2NSRSClosedGridTaylor.measurable_closedGridDerivedIntrinsicGqIntegrand`
combines the closed-grid Taylor selector, Borel Cramer scale, newly Borel
intrinsic normal Gram, and literal Gaussian factor.  It is only a
measurability theorem.  N2 must still prove one intrinsic *integrability*
bound and then use that same bound for all numerator and denominator limits.

## Proof-work protocol

This node follows the blueprint workflow used in Tao-associated collaborative
Lean projects: first freeze a human-readable statement and a dependency edge,
then prove independently checkable atomic lemmas, and only then promote the
assembled theorem after a fresh kernel build.  The relevant public workflow
references are the Lean community
[blueprint project template](https://github.com/leanprover-community/LeanProject)
and Tao's
[description of the PFR blueprint workflow](https://terrytao.wordpress.com/tag/blueprint/).
For this bridge the atomic nodes are deliberately: compact Lipschitz product
cell; literal zero-slice identification; exact Hausdorff normalization; and
countable `G_q` assembly.  An external coarea theorem may be cited in the
paper proof, but it is never entered as a local Lean axiom or allowed to
silently discharge more than its stated node.

## Falsification checks

- If the inverse product chart cannot be restricted to a product neighbourhood
  with the required Lipschitz control, the current F-side class is too weak.
- If the zero slice cannot be given its stratum Hausdorff measure without an
  added atlas datum, local ownership is too weak and N1 must be strengthened
  geometrically.
- If the distortion needs a per-cell summable coefficient not bounded by
  `closedGridDerivedIntrinsicGqIntegrand`, the NSR-S claim retires rather than silently adding
  an envelope.
- If the actual prior cannot be normalized from the declared Gaussian density,
  or cannot be proved dominated by it, the (G_q)-to-posterior claim retires
  for that model; arbitrary probability-prior reassembly is not a substitute.
