# 00->05 proof-progress audit

Date: 2026-09-15

This audit records current verified evidence rather than inferring parent-gate
completion from local Lean declarations.

| Work item | Verified current evidence | Status | Exact remaining condition |
| --- | --- | --- | --- |
| G0-1 / G0-2 | Baseline and reproducibility are recorded in the current reconciliation; the trusted boundary replays the registered declarations. | passed | None within these gates. |
| G1-1 | Primary theorem-level comparator decisions are recorded in the current reconciliation. | passed | None within this comparator screen. |
| G1-2 | Borel literal bases, compact local rectangles, periodic explicit product owners, Tonelli sections, and the product-saturated local charge interface are checked. The least-index positive-volume/empty-own-slice models are checked. | in_progress | Derive a measurable physical refinement with section control, exact or a.e. reassembly, and one-time base charge from general NSR-S geometry. |
| G2-1 | Fixed local chart and literal fixed-slice area components are available. | in_progress | Derive the nonlinear global normal/Hausdorff coarea and countable physical assembly. |
| G2-2 | Compact constant-rank core mass and countable-tail aggregation are checked, under their explicit physical-budget hypotheses. | in_progress | Derive a measurable single-use physical charge transport and uniform summable physical tail budget. |
| G2-3 | Finite-noise normalization, local limits, finite-head suppression, and periodic witness selection are available. | in_progress | Supply the G1/G2 global tail/reassembly inputs and matching full evidence upper order. |
| G3 / G4 | Downstream local atoms exist, but their upstream G2 inputs are not established. | blocked downstream | Complete the required G2 gates and the separately recorded PDE/operator conditions. |
| R7 selected exact-family lead | Scoped exact-family theorem inputs and matrix Gram determinant algebra are kernel-checked. | priority_unverified | Complete the selected scoped theorem, independent adversarial audit, theorem-page non-subsumption comparison, reproducible manuscript package, and dated journal classification before any achieved label. |

## New evidence in this replay

* `R7CriticalMellinRemainderTailAtom.lean`: the renormalized critical Mellin mass converges, `M(T)-log T → ∫ r`, where `r=w_(1/2)-(1+t)^(-1)` is proved integrable by a `t^(-2)` tail. The constant has not been identified as `log 4`. `R7CriticalRootSecondOrderNatAtom.lean` proves `(T(n)-2n)/log n → 1` for selected nonnegative literal natural roots. These are scalar asymptotic results only.

* `R7CriticalRootNatAsymptoticAtom.lean`: every selected nonnegative literal critical-root sequence at integer cutoff satisfies `T(n)/(2n) → 1`. It is proved from the checked logarithmic correction and `log n/n→0`; it is a scalar leading-root result, not a second-order or general-family result.

* `R7CriticalNormalizerNatAsymptoticAtom.lean`: for every selected nonnegative literal critical-root sequence at integer cutoffs, the actual equation-(49) scalar normalizer satisfies `K(n,1/2)/log n → 1`. The proof divides only eventually (`n≥2`) and squeezes between `(log(2n)-2)/log n` and `(log(4n)+6)/log n`. It proves the scalar exact-family leading ratio only; second-order terms and all non-scalar/general-law claims remain open.

* `R7CriticalMellinSharpLowerAtom.lean`: the literal critical Mellin mass obeys the unit-leading bound `log T ≤ M(T)` for `T≥1`, and the literal root normalizer obeys `log T-2≤K`. Together with the independently checked harmonic upper and tail comparison it yields the registered coarse bracket `log(2L)-2≤K(L,1/2)≤log(4L)+6` at nonnegative critical roots for `L≥1`. This remains a quantitative bound, not a sharp asymptotic or probability/TV statement.

* `R7CriticalMellinInitialSegmentAtom.lean`: the critical root-truncated Mellin mass has a checked initial-segment reference bound `∫_(0,1] w_(1/2) ≤ 2`, built from the exact square-root singularity integral. This is a finite-head estimate only; the full logarithmic upper bound and normalizer scaling remain open.

* `R7GramFactorConstruction.lean`: for arbitrary finite real fixed matrix
  `A` and nonnegative `s`, the CFC positive square root of `I+sAᵀA` is
  verified as a literal transpose Gram factor.  It closes the conditional
  factor predecessor and yields the full arbitrary-coordinate Gaussian-prior
  fibre normalizer `det(I+sAᵀA)^(-1/2)`.  This is only the normal-fibre step
  of manuscript (49); tangential integration, soft-cutoff asymptotics, and
  TV remain unproved.

* `R7LogTailScalarIntegrableRegime.lean`: for `beta>1/2`, the scalar
  equation-(49) uncut weight is integrable and a bounded, measurable,
  pointwise-convergent cutoff sequence has the registered DCT integral limit.
  This remains an abstract bridge: actual moving-phase convergence and the
  limiting Beta evaluation remain open.

* `R7LogTailScalarEquation49Normalizer.lean`: the literal scalar `d=1,A=1`
  iterated normalized Gaussian-product tilt is exactly reduced to the
  equation-(49) `t=x²` integral.  It joins verified fibre integration,
  phase-factor algebra, and square-coordinate COV; it does not establish a
  product-measure Fubini theorem, `K` integrability/asymptotics, a
  non-diagonal matrix result, or a TV limit.

* `P2ActualCompactStratumCoreMass.lean`: finite physical-rectangle mass bound
  on a compact constant-rank core, retaining repeated charges.
* `P2CompactCoreCountableTailAggregation.lean`: analytic combination of such
  a core with a disjoint tail only when a common summable physical budget is
  supplied.
* `P2NSRSPeriodicSheetProductSaturation.lean`: an explicit product-saturated
  periodic sheet owner, with its literal normal sections and unique owner.
* `P2NSRSProductSaturatedSubcellCharge.lean`: the per-cell local charge bound
  under an explicit product-saturation condition.
* `P2AllocatedRectangleZeroBaseObstruction.lean`: a compact-core local
  rectangle can meet a later allocated cell in positive volume with empty
  zero fibre.
* `P2NSRSPeriodicSheetChartCompatibleProduct.lean`: periodic sheet points
  admit actual local NSR-S Euclidean normal-times-tangent chart regions with
  the literal zero-normal stratum criterion.
* `P2LeastIndexSingleChargeTransportObstruction.lean`: least-index cells
  cannot even be product-saturated by disjoint cross-cell tangent bases.
* `R7MatrixGaussianKernelReduction.lean`: the fixed-matrix Gaussian exponent
  has an exact Gram-form reduction and a coercivity-conditional cutoff bound.
* `P2ActualZeroSliceLiteralHausdorff.lean`: local actual zero-slice area is
  identified with a literal-fibre Hausdorff formula on the same ball; closed
  tangent subcells have compact, Borel actual images.
* `P2NSRSFullCOVCertificateLayerBoundary.lean`: Borel COV layers are isolated
  as the exact unproved condition for measurable reciprocal-grid selection.
* `R7MatrixGramCoercivityLeanAtom.lean`: a supplied left inverse yields an
  explicit finite-dimensional Gram coercivity coefficient.
* `P2NSRSCylindricalNormalDomain.lean`: a chart-verifiable cylindrical
  subcell has its exact local product/base decomposition and local charge.
* `R7MatrixInvertibleCoercivityLeanAtom.lean`: `det A != 0` supplies an
  adjugate inverse, explicit Gram coercivity, and a pointwise kernel bound.
* `P2NSRSInternalRemainderGaussianTail.lean`: a derived logarithmic residual
  barrier yields an independent polynomially vanishing ambient posterior tail.
* `R7MatrixSoftCutoffLeanAtom.lean`: a positive spectral channel has the
  quantified one-sided cutoff loss and denominator-cleared tail bounds.
* `R7MatrixSoftCutoffFactorizationAtom.lean`: a supplied verified Gram
  inverse gives the exact determinant factoring used before the active matrix
  soft cutoff; inverse construction and all asymptotics remain open.
* `P2NSRSInternalRemainderThresholdGeometry.lean`: fixed residual gaps, and
  a compact omitted-region specialization, imply the conditional tail barrier.
* `R7MatrixSoftCutoffProductLeanAtom.lean`: finite supplied soft-cutoff
  channels have a quantified product loss and a one-channel product tail bound.
* `R7DiagonalGramSoftCutoffBridge.lean`: that finite product is the exact
  determinant cutoff only for an explicitly diagonal nonnegative Gram model.
* `P2NSRSCompactCoreGapComposition.lean`: an explicit physical-core posterior
  bound and a compact residual-gap remainder compose at ambient level.
* `P2ActualCompactStratumCorePosteriorBound.lean`: same-rank compact literal
  core likelihood bounds now divide by a genuine full-evidence floor.
* `P2NSRSPeriodicSheetExplicitGridCOV.lean`: an explicit periodic-sheet
  affine certificate has closed grid layers and a measurable constant selector.
* R7's explicit diagonal Gram model now shares one checked coordinate-square
  representation between its determinant cutoff and Gaussian kernel.
* `R7DiagonalGaussianIntegral.lean`: every fixed nonzero one-dimensional
  diagonal channel has the exact Gaussian normalization
  `(2*pi)^(1/2)/|b|`; this has no arbitrary-matrix or asymptotic consequence.
* `R7FiniteDiagonalGaussianProduct.lean`: finite literal-coordinate diagonal
  Gaussian kernels have an exact product normalizer, by a checked finite
  Fubini factorization.
* `R7MatrixInverseFrobeniusPositiveLeanAtom.lean`: a finite-dimensional left
  inverse makes its Frobenius coefficient strictly positive, closing that
  side condition in the existing pointwise coercivity bound.
* `P2NSRSFinitePhysicalBaseOneTimeCharge.lean`: finite allocated-rectangle
  physical-base pieces are disjoint and have exact one-time charge accounting.
* `P2NSRSAsymptoticPhysicalReassembly.lean`: a vanishing bounded-Lipschitz
  observable tail transfers a witness law limit to the literal law.
* `R7FiniteDiagonalGramNormalizer.lean`: the literal diagonal matrix Gram
  Gaussian has its exact finite determinant normalizer.
* `P2NSRSFiniteProductSaturatedBudgetAggregation.lean`: finite
  product-saturated normal-coordinate budgets collapse to one physical-base
  charge when the explicit chart-charge coherence condition holds.
* `P2NSRSCanonicalSlicePhysicalTail.lean`: a same-cell slice-charge bound
  yields a uniform tail for the original shifted allocated physical union.
* `P2NSRSCanonicalSliceExactAssembly.lean`: the Borel, pairwise-disjoint
  canonical labels now exactly reassemble literal zero-fibre mass, including
  the intrinsic `G_q` child-charge specialization; no positive-noise claim.
* `P2NSRSCountablePhysicalBaseAreaAggregation.lean`: countably many Borel
  allocated rectangle bases have exact set, measure, and conditional local-area
  reassembly with no repeated physical-base charge.
* `P2CanonicalSliceLocalChargeCountermodel.lean`: the literal same-cell
  charge premise for the canonical physical tail fails in the checked
  least-index positive-mass/zero-slice model.
* `R7SquareMatrixGaussianIntegral.lean`: every finite invertible real square
  matrix has an exact R7 Gram Gaussian normalizer on its stated Euclidean
  coordinate volume.
* `P2LeastIndexOwnTraceProductSaturationCountermodel.lean`: the checked
  later least-index cell cannot be product-saturated over its own empty trace.
* `P2NSRSActualZeroSlicePhysicalBaseArea.lean`: local actual zero-slice
  physical bases have an exact Hausdorff/normal-Gram area formula.
* `R7SquareMatrixPrecisionGaussianIntegral.lean`: the R7 square-matrix
  Euclidean normalizer now has an exact positive-precision form.
* `R7SquareMatrixPrecisionGaussianProbability.lean`: that precision kernel
  is integrable and has total Euclidean mass one.
* `R7AffineMatrixPrecisionGaussianProbability.lean`: arbitrary affine
  centres preserve the fixed finite-dimensional square-matrix precision
  Gaussian probability normalization.
* `R7AffineBranchFixedMatrixPhaseBridge.lean`: exact affine fibre masses
  yield the inverse-determinant two-branch sign ratio and its sharp fairness
  criterion used by the scoped R7 fixed-matrix phase family.
* `R7_AFFINE_BRANCH_MATRIX_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`: the
  Lean affine branch factor is integrated with an explicit manuscript proof
  boundary and a clean two-pass PDF replay.
* `R7_AFFINE_BRANCH_MATRIX_INDEPENDENT_AUDIT_20260915.md`: an independent
  calculation and Lean replay confirm the fixed-matrix normalizer, inverse-
  determinant branch orientation, and fairness iff criterion.
* `P2NSRSCountableActualZeroSliceAreaAssembly.lean`: a supplied countable
  actual-zero-slice allocation realization has exact physical-base Hausdorff
  area reassembly.
* `P2NSRSAllocatedPieceActualZeroSliceObstruction.lean`: an ambient
  allocated rectangle cannot equal an actual zero-slice image unless it lies
  entirely in the literal zero fibre; the least-index `D1` refutes that route.
* `P2NSRSAllocatedPieceZeroFibreRestriction.lean`: allocated physical bases
  are their zero-fibre restrictions, which reassemble countably and provide
  the correctly scoped actual-zero-slice area interface.
* `P2NSRSSingleActualZeroSliceRectangle.lean`: one genuine closed actual
  zero-slice subcell realizes the corrected physical-base image and full
  restricted-allocation Hausdorff/normal-Gram area formula.
* `P2NSRSCountableVariableActualZeroSliceAreaAssembly.lean`: countably many
  pieces with variable local strata and charts assemble exactly when their
  zero-fibre restrictions are actual slice images at one common Hausdorff
  dimension.
* `P2NSRSCountableVariableActualZeroSliceCommonRank.lean`: common derivative
  or normal rank supplies that common dimension, including a concrete owned
  inverse-slice rank-stability-ball family.
* `P2G1_2ENNRealPhysicalTubeReassembly.lean`: literal countable disjoint
  physical reassembly aggregates ENNReal local section budgets without a
  signed-integrability assumption.
* `P2NSRSNormalizedPosteriorTailTransport.lean`: exact shifted physical
  reassembly and a cellwise intrinsic-charge envelope imply the normalized
  posterior tail vanishes.
* `P2LocalGaussianEnvelopeCellBound.lean`: a small-radius Gaussian envelope
  gives exactly the same-cell intrinsic-charge bound required by that tail
  transport theorem.
* `R7FixedBranchCutoffStability.lean`: quantitative two-branch cutoff
  remainder stability converts verified branch remainders into sign-mass
  convergence, without asserting a polynomial-phase remainder estimate.
* `R7FixedMatrixPolynomialPhaseCutoffRemainder.lean`: the genuine scalar
  quadratic phase has a vanishing literal Gaussian cutoff tail, yielding the
  corresponding fixed two-branch sign-mass convergence.
* `R7AffineFixedMatrixGaussianCutoffTail.lean`: all finite-dimensional fixed
  affine Gaussian fibres have vanishing literal hard-cutoff tails, with the
  resulting two-branch convergence to the inverse-determinant law.
* `R7AffineFixedMatrixBoundedTiltCutoffTail.lean`: bounded measurable tilts
  preserve the literal hard-cutoff tail but change the limiting sign law to
  the ratio of weighted masses unless a common-factor identity is supplied.
* `R7AffineFixedMatrixStandardGaussianProductTilt.lean`: the literal finite
  coordinate standard-Gaussian product, both unnormalized and normalized,
  supplies a positive bounded tilt and checked hard-cutoff convergence to
  its weighted branch law.
* `R7AffineTiltedTranslationCOV.lean`: arbitrary tilts have an exact centre
  translation in every finite dimension and a full one-dimensional affine
  Jacobian formula.
* `R7AffineTiltedMatrixCOV.lean`: continuous Euclidean finite-coordinate
  integrands obey the exact square-matrix determinant change of variables,
  including continuous centred pullback tilts of the Gaussian energy.
* `R7AffineFixedMatrixSmallNoiseStability.lean`: unweighted, fixed invertible
  affine branches have a precision-invariant law and a literal reciprocal-noise
  limit equal to the inverse-determinant sign law.
* `R7EuclideanNSRSGaussianPriorBridge.lean`: the finite-coordinate R7
  standard-Gaussian product equals the NSR-S Gaussian weight pointwise.
* `R7NonlinearQuarticPhaseCutoff.lean`: a coercive quadratic-plus-quartic
  phase has an integrable Gaussian majorant, a vanishing hard cutoff tail,
  and an exact two-branch cutoff sign-mass limit.
* `R7NonlinearQuarticPhaseSmallNoise.lean`: the rescaled quartic correction
  converges pointwise and under an integrable Gaussian majorant, yielding
  convergence of its full unnormalised normal mass to the quadratic mass.
* `R7NonlinearQuarticPhaseSmallNoiseBranches.lean`: the two positive
  quartic branch masses normalize to a probability that converges to the
  exact quadratic-Gaussian-mass weighted branch law.
* `R7NonlinearQuarticPhaseCutoffReassembly.lean`: literal closed-cutoff
  integrals plus open outside tails exactly reassemble the full quartic
  mass, so the actual two-branch cutoff probability has the claimed limit.
* `R7NonlinearQuarticPhaseTV.lean`: the fixed one-dimensional rescaled
  quartic density converges in normalized `L¹`, hence in its explicitly
  defined half-`L¹` total variation, to its quadratic Gaussian core.
* `R7StaticMatrixPolynomialPhaseNormalizerAtom.lean`: the active
  fixed-matrix family has its exact finite-dimensional normal-fibre Gaussian
  integral, including the `ε^q a(x)^(-q)|det A|^(-1)` scaling.
* `R7LogTailScalarGaussianNormalizer.lean`: the active family’s
  `d=1,A=1` Gaussian-prior fibre integral has the exact
  `(1+(a/ε)^2)^(-1/2)` normalizer.
* `R7LogTailDiagonalGaussianPriorNormalizer.lean`: the Gaussian-prior
  fibre integral is now exact in every finite literal coordinate dimension
  for an explicitly diagonal fixed matrix, yielding
  `det(I+sAᵀA)^(-1/2)`; arbitrary non-diagonal matrices remain open.
* `R7GeneralMatrixGaussianPriorConditional.lean`: the same GP-fibre
  formula is exact for arbitrary fixed matrix coordinates conditional on a
  certified Gram square factor; constructing that certificate is open.
* `R7LogTailScalarPhaseFactorization.lean` ties the scalar fibre integral
  exactly to `S_L` and factors it into the active positive soft cutoff.
* `R7LogTailScalarMatrixSoftCutoff.lean` supplies both equation-(50) bounds
  for the scalar fixed-matrix case.
* `R7LogTailScalarPhaseRootAtoms.lean` supplies the phase derivative,
  monotonicity/root uniqueness, exact root equation, and critical-remainder
  identity behind manuscript equations (40)--(42), with no asymptotic claim.
* `R7ScalarSquareCoordinateAtom.lean`: exact scalar `t=x²` change of
  variables produces the manuscript's `t^(-1/2)` weight, without imposing
  an extra regularity hypothesis on the Bochner-integral equality.
* `R7LogTailScalarEquation49Normalizer.lean`: the scalar `d=1,A=1`
  iterated Gaussian-product tilt is exactly reduced to the manuscript's
  equation-(49) (K) integral; Fubini and asymptotics remain open.
* `R7_QUARTIC_MANUSCRIPT_BRIDGE_AUDIT_20260915.md`: source hashes and
  theorem-line checks establish that this local quartic family does not match
  the active logarithmic-tail manuscript; the route is narrowed accordingly.
* `R7OriginalCoordinateGaussianTiltCounterexample.lean`: exact scalar tilted
  masses give a checked counterexample to determinant-only weighting for a
  general original-coordinate Gaussian tilt.
* `P2CrossCellPhysicalBaseRedistributionSufficient.lean`: finite cross-cell
  product pieces aggregate through explicit single-use owner budgets.
* `P2PeriodicIsolatedCrossCellRedistribution.lean`: the explicit periodic
  isolated family derives the geometric, measurable, and owner-budget inputs
  of finite cross-cell aggregation from its actual allocation.
* `P2PeriodicIsolatedCountableCrossCellRedistribution.lean`: the periodic
  isolated model has exact countable physical reassembly and shifted tail
  control from its explicit summable base charge.
* `P2PeriodicIsolatedShiftedPhysicalTail.lean`: the actual periodic
  Gaussian posterior density has a summable shifted isolated-tube charge and
  a fixed-noise physical tail tending to zero; division by positive periodic
  evidence gives the corresponding normalized posterior-probability tail.
* `P2NSRSCompactCoreGapComposition.lean` now instantiates its compact core
  posterior premise, conditional on literal ambient compact-cover reassembly.
* `P2NSRSPeriodicCompactCoreGapEvidence.lean` rules out that compact-cover
  interface for nondegenerate ambient periodic-sheet truncations.

The historical trusted-boundary replay before the 2026-09-18 registration correction checked 12,225 VPSP
declarations; see the dated replay correction below for the current 12,336-declaration result. All declarations listed above stay within the standard
`propext`, `Classical.choice`, and `Quot.sound` axiom boundary.  This audit
does not change any parent status in the table.


## 2026-09-18 replay correction

The current `lake env lean scripts/NSRTrustedBoundary.lean` replay checks
12,426 VPSP declarations after registering the R7 log-tail/Mellin remainder atoms.
The refreshed citation scan finds 317 cited Lean sources, 799 local sources in the registered import closure, 0 missing files, and 0 uncovered cited files after one explicitly disposition-excluded untrusted candidate. The manifest itself is seeded as a non-Lean closure root; rejected candidates are recorded separately because they depend on `sorryAx`.

## 2026-09-18 hard-proof continuation replay

Subsequent kernel-checked atoms added finite head-plus-tail posterior BL
reassembly (`P2PosteriorFullFiniteHeadTailReassembly20260918.lean`), the
normalized posterior tail envelope bridge, and the dominated normalized weak
source limit. They remain conditional interfaces: the global allocation/image,
chart-envelope, noise-independent source-majorant, and evidence-limit
hypotheses are not derived from the general NSR-S definitions. The latest
replay completed 9470 build jobs, checked 12525 trusted declarations, and
reported 339 cited / 822 closure sources with zero missing or uncovered files.
Parent statuses in the table are unchanged.

Verification refresh (2026-09-18): registration of the measurable owner-index
and R7 second-half decay atoms yields 9474 FlowA jobs, 12536 trusted-boundary
declarations, and coverage 343 cited / 826 closure with zero missing or
uncovered sources. Gate statuses are unchanged: R7 is still
`priority_unverified`, while G1-2 and G2-2 remain `in_progress`.

### 2026-09-18 — allocated physical-base image interface

Added `G1_2AllocatedPhysicalBaseWindowImage20260918.lean`. The result is an
exact fixed-window image/pullback formula for the canonical physical base,
conditional on its containment in the fixed actual-slice image. It has no
`sorryAx`; the containment remains the unresolved allocated-to-image geometry,
so no parent gate is promoted.

Verification refresh (2026-09-18, canonical residual-tail bridge): the new
G2-2 specialization passed kernel checking without `sorryAx`; full replay is
9477 jobs, trusted boundary 12538 declarations, and coverage 345 cited / 828
closure with zero missing or uncovered sources.  The theorem closes only the
canonical tail-definition bridge under the explicit local envelope and does
not promote G2-2.

Latest verification refresh (2026-09-18): after the R7 full moving-head and
G1-2 image-interface registrations, FlowA replay is 9478 jobs, trusted boundary
12541 declarations, and coverage is 346 cited / 829 closure with zero missing or
uncovered sources. These counts are verification scope only; unresolved
geometry and general NSR-S bridges remain recorded in the gate table.

Latest verification refresh (2026-09-18): G2-3 observable mass-tail reassembly
and the G3-2 two-point centered-source obstruction are registered. The replay is
9481 jobs, trusted boundary 12551 declarations, and coverage 349 cited / 832
closure, with zero missing or uncovered sources. The obstruction is not an
NSR-S instantiation and does not alter the gate claim beyond preserving G3-2 as
`blocked`.

### G2-1 update (2026-09-18)

`G2_1DirectionalOwnerWindowAreaBridge20260918.lean` proves a conditional
physical-base image bridge: local area geometry derives slice-image
containment in the zero fibre, while explicit owner-cell and normal-window
witnesses yield exact restriction/image equality. Generic allocation still
does not derive those witnesses; G2-1 remains `in_progress`.

Latest verification refresh (2026-09-18): the G4 graph-closure stationary-limit
atom is registered and kernel-checked. It closes only an abstract sub-obligation;
NSR-S source, energy, and domain identification remain unproved.

Latest verification refresh (2026-09-18): the G1-2 chart-transition atom is
registered and verified. Current replay is 9483 jobs, trusted boundary 12555
declarations, coverage 350 cited / 834 closure, with zero missing or uncovered
sources. Ordinary chart overlap remains insufficient without the explicit
normal-window map certificate.

Latest baseline refresh (2026-09-18): 9483 FlowA jobs, 12555 trusted
VPSP declarations, 351 cited / 834 closure sources, with zero missing or
uncovered sources.

Latest verification refresh (2026-09-18): the measurable section pullback and
static weak-PDE obstruction are registered. The replay is 9485 jobs, trusted
boundary 12565 declarations, and coverage 352 cited / 836 closure with zero
missing or uncovered sources. G3-1 remains blocked by the genuine PDE bridge.

Latest verification refresh (2026-09-18, static weak-PDE obstruction replay):
FlowA build completed 9485 jobs; trusted boundary checked 12565 VPSP
 declarations; coverage is 353 cited / 836 closure with zero missing or
uncovered sources. `P3StaticWeakPDENonuniquenessObstruction20260918.lean`
shows an abstract fixed-curve/non-unique-static-limit obstruction only; G3-1
remains blocked for the genuine NSR-S PDE bridge.

Latest verification refresh (2026-09-18): the measurable-section countermodel,
minimal image interface, and conditional G3-1 velocity bridge are registered.
The replay is 9488 jobs, trusted boundary 12576 declarations, coverage 354
cited / 838 closure, with zero missing or uncovered sources. Their explicit
geometric/PDE premises preserve the existing gate statuses.

Coverage disposition refresh (2026-09-18): the retired duplicate P3 source is
explicitly disposition-excluded by the audit script; current coverage is 355
cited / 838 closure with zero missing or uncovered sources.

2026-09-19 R7 update: the literal scalar exact normalizer limit is proved under
explicit critical-root hypotheses; the general NSR-S physical normalizer/phase
identification remains unproved, so the gate is not promoted.

2026-09-19 replay refresh: 9491 FlowA jobs, 12584 trusted declarations, and
358 cited / 841 closure sources; missing and uncovered counts are zero.

### 2026-09-19 — G2-1 countable assembly disjointness

The registered Dirac model in `G2_1CountableAssemblyDisjointnessCountermodel20260919.lean`
proves that measurable countable cells without pairwise disjointness do not
admit the required union-to-tsum area identity. This sharpens the global
G2-1 blocker; it does not instantiate NSR-S or close the allocation/image
bridge.

Latest verification refresh (2026-09-19): `R7FixedMatrixMovingScalePhaseBridge20260919.lean`
is kernel-checked and registered. The fixed-matrix moving-precision/moving-centre
branch ratio is exactly the inverse-determinant law at every index. Full FlowA
replay is 9495 jobs; trusted boundary is 12610 declarations; coverage is 362
cited / 845 closure sources, with zero missing or uncovered. This remains a
fixed-matrix bridge and does not close the general R7 phase/model gate.

### 2026-09-19 — G2-2 actual-tail mass transport

The new registered theorem transfers canonical residual-tail posterior decay
onto the literal near-level residual tail under only nonnegativity and
integrability.  It removes a one-way tail-definition obstacle while preserving
G2-2 `in_progress` because the local envelope and image realization are not
proved.

2026-09-19 G1-2/G2-1: registered `P2AllocatedRectangleLocalCOVContainmentObstruction.lean`;
chart-target containment plus exact inverse agreement does not imply owned
local-COV-source containment. Gates remain in progress.

Latest verification refresh (2026-09-19): the actual-tail mass transport atom
and local-COV containment obstruction are fully replayed. FlowA completed 9497
jobs; trusted boundary checked 12631 declarations; coverage is 363 cited / 847
closure sources, with zero missing or uncovered. The former temporary missing
OLean condition is resolved. Parent gates remain unchanged: G1-2/G2-2 retain
their explicit geometry and envelope obligations.

Latest verification refresh (2026-09-19): finite allocated slice rectangle
refinement is registered and replayed. FlowA completed 9498 jobs; trusted
boundary checked 12637 declarations; coverage is 364 cited / 849 closure
sources, with zero missing or uncovered. G1-2 remains in_progress because the
new theorem starts from an already allocated literal slice head.

### 2026-09-19 — G2-2 local-envelope actual-tail bridge

The local Gaussian cell bound is now connected to actual near-level tail decay
through canonical intrinsic-cell transport and the proved actual-tail subset.
The result is conditional under explicit envelope/localization and normalization
hypotheses, so G2-2 remains `in_progress`.

Latest verification refresh (2026-09-19): G2-2 local-envelope composition and
R7 general fixed-matrix soft-cutoff monotonicity are registered and trusted.
FlowA completed 9500 jobs; trusted boundary checked 12641 declarations;
coverage is 366 cited / 850 closure sources, with zero missing or uncovered.
G2-2 remains conditional on the stated envelope/localization and image
realization hypotheses; R7 remains fixed-matrix evidence.

### 2026-09-19 — G2-3 observable tail-mass obstruction

A kernel-checked filter-level obstruction now records why geometric tail mass
alone cannot supply the observable-wise law/head bound required for BL
reassembly. G2-3 remains `in_progress` pending that explicit decomposition.

Final replay refresh (2026-09-19): the G2-3 observable-tail obstruction and
R7 fixed-matrix cutoff comparison are registered and trusted. FlowA completed
9502 jobs; trusted boundary checked 12644 declarations; coverage is 368 cited /
852 closure sources, with zero missing or uncovered. G2-3 remains in_progress:
scalar tail control still needs observable law/head reassembly.

### 2026-09-19 — G2-3 tail-measure observable domination

A kernel-checked conditional bridge now turns `law = head + tailMeasure` into
the observable-wise unit-BL discrepancy bound required for full reassembly.
The actual NSR-S tail-measure decomposition is still absent; G2-3 remains
`in_progress`.

Final verification refresh (2026-09-19): the conditional G2-3 observable-mass
interface and R7 quantitative matrix cutoff bound are trusted. FlowA completed
9504 jobs; trusted boundary checked 12647 declarations; coverage is 370 cited /
854 closure sources, with zero missing or uncovered. G2-3 remains in_progress
because the actual NSR-S tail-measure decomposition is not constructed.

### 2026-09-19 — G2-3 conditional full BL reassembly

A kernel-checked composition theorem now derives full BL convergence from
finite weighted-head limits plus an explicit vanishing tail-measure
remainder. G2-3 remains `in_progress` because NSR-S must still provide that
measure decomposition and its integrability.

Final verification refresh (2026-09-19): the conditional G2-3 full BL
composition and R7 fixed-matrix tail-vanishing atom are trusted. FlowA
completed 9506 jobs; trusted boundary checked 12650 declarations; coverage is
372 cited / 856 closure sources, with zero missing or uncovered. G2-3 remains
in_progress because the actual NSR-S tail-measure decomposition is absent.

### 2026-09-19 — G2-3 concrete decomposition obstruction

The concrete `[0,1]` Dirac model confirms that a named scalar tail mass does
not produce observable domination without a law/head measure decomposition.
G2-3 remains `in_progress`.

Final verification refresh (2026-09-19): the concrete G2-3 decomposition
obstruction and fixed-matrix soft branch-ratio convergence atom are trusted.
FlowA completed 9508 jobs; trusted boundary checked 12665 declarations;
coverage is 374 cited / 858 closure sources, with zero missing or uncovered.
The obstruction is abstract and does not alter the NSR-S gate status.

Latest verification refresh (2026-09-19): the fixed-matrix hard/soft branch
composition is registered and trusted. FlowA completed 9509 jobs; trusted
boundary checked 12668 declarations; coverage is 375 cited / 859 closure
sources, with zero missing or uncovered. The theorem remains conditional on
soft-factor and hard-remainder limits.

### 2026-09-19 — G2-3 finite-tail bounded-observable corollary

A registered finite-tail corollary reduces the conditional BL interface to
explicit head/law integrability plus the missing NSR-S tail-measure
construction.

Final verification refresh (2026-09-19): the finite-tail observable corollary
is trusted; G1-2/R7 candidate audits found no additional unregistered clean
atoms. FlowA completed 9510 jobs; trusted boundary checked 12671 declarations;
coverage is 376 cited / 860 closure sources, with zero missing or uncovered.
G2-3 remains conditional on actual NSR-S tail construction and decomposition.

### 2026-09-19 — G2-3 minimal finite-tail interface

A new theorem derives all tail-side integrability internally from finite tail
mass, isolating the remaining law/head decomposition and integrability
obligations.

Final verification refresh (2026-09-19): the minimal finite-tail observable
interface is trusted. FlowA completed 9511 jobs; trusted boundary checked 12672
declarations; coverage is 377 cited / 861 closure sources, with zero missing or
uncovered. G2-3 remains in_progress because NSR-S has not supplied the
law=head+tail decomposition.

### 2026-09-19 — G2-3 minimal conditional BL reassembly

A shortened composition theorem removes redundant tail-side integrability
premises and records the exact remaining analytic contract for full BL law
convergence.

Final verification refresh (2026-09-19): the minimal conditional BL
reassembly theorem is trusted. FlowA completed 9512 jobs; trusted boundary
checked 12673 declarations; coverage is 378 cited / 862 closure sources, with
zero missing or uncovered. G2-3 remains in_progress because actual NSR-S
tail-measure decomposition and law/head integrability are absent.

Final verification refresh (2026-09-19): the R7 fixed-matrix direct soft-cutoff
limit is trusted. FlowA completed 9513 jobs; trusted boundary checked 12675
declarations; coverage is 379 cited / 863 closure sources, with zero missing or
uncovered. The result remains fixed-matrix conditional evidence.

### 2026-09-19 — G2-3 tail construction from head domination

The minimal decomposition condition is now formalized: finite head plus
measure domination constructs `tail = law - head` and exact reassembly.
NSR-S head domination remains absent.

Final verification refresh (2026-09-19): the tail-measure-from-head-domination
atom is trusted. FlowA completed 9514 jobs; trusted boundary checked 12676
declarations; coverage is 380 cited / 864 closure sources, with zero missing or
uncovered. G2-3 remains in_progress because NSR-S finite-head domination is not
proved.

### 2026-09-19 — G2-3 tail-mass normalization bridge

A pointwise ENNReal normalization identity is registered for subtraction tails;
NSR-S head domination remains the blocker.

Final verification refresh (2026-09-19): G2-3 tail normalization and R7
fixed-matrix determinant cutoff decay are trusted. FlowA completed 9516 jobs;
trusted boundary checked 12679 declarations; coverage is 382 cited / 866
closure sources, with zero missing or uncovered.

### 2026-09-19 — G2-3 exact tail criterion

A kernel-checked iff identifies finite-head domination as necessary and
sufficient for a nonnegative tail-measure reassembly.

### 2026-09-19 — G2-3 sequence-level observable reassembly

`G2_3SequenceBLObservableReassembly20260919.lean` adds a kernel-checked
sequence form of the conditional BL bridge. Under exact `law = head + tail`
measure decomposition and explicit test integrability, each fixed unit-BL
observable discrepancy is bounded by the tail mass; convergence of tail masses
along `atTop` implies observable convergence. This does not construct the
NSR-S tail-measure decomposition or finite-head domination, so G2-3 remains
`in_progress`.
