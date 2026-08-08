# Lean4 proofs for OU-regularized conditional transport

## Quick start / 快速开始

This repository is a standalone Lean 4 workspace for the formal proof
artifacts and analytic companions.  It pins Lean **v4.32.1** and the matching
Mathlib revision in [`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json); use the project-managed toolchain
rather than a globally selected Lean version.

### 1. Install Lean / 安装 Lean

The recommended interactive setup is VS Code plus the official **Lean 4**
extension.  Its setup guide installs `elan`, Lean's version manager.  For a
terminal-only setup on Linux/macOS:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
source "$HOME/.elan/env"
```

Confirm that `elan` is available, then clone this private repository and enter
it:

```bash
git clone git@github.com:silverenternal/noise-selected-rectification-lean.git
cd noise-selected-rectification-lean
elan --version
```

HTTPS cloning is equally valid.  Access requires an account authorized for the
private repository.

### 2. Resolve dependencies and build / 获取依赖并构建

[`Lake`](https://lean-lang.org/documentation/setup.html) is Lean's project and
package tool.  The first build reads `lake-manifest.json`, downloads the pinned
Mathlib dependency into `.lake/packages/`, and compiles the declared library
roots.  This may take several minutes; subsequent builds reuse `.lake/build/`.

```bash
lake build        # fetch locked dependencies if needed, then build FlowAArchitectureProofs

# Optional: refresh the dependency lock only when intentionally updating it.
lake update
git diff -- lake-manifest.json
```

For an ordinary reproducibility check, run only `lake build`: it honors the
committed lock file.  `lake update` may change `lake-manifest.json` and should
be reviewed and committed only as a deliberate dependency upgrade.

Do not commit `.lake/`: it is a reproducible local dependency/build cache and
is intentionally ignored.

### 3. Check a proof while developing / 开发时检查证明

Run Lean through Lake so it always uses this repository's pinned toolchain and
dependencies:

```bash
# Compile one file and show diagnostics.
lake env lean Research/NoiseSelectedRectification/FiniteStratifiedGaussianPosteriorSelection.lean

# Rebuild the complete declared library after cross-file changes.
lake build
```

In VS Code, open this repository folder (not an individual file).  The Lean
extension will detect `lean-toolchain` automatically and expose goals and
diagnostics inline.  Source files are authoritative; generated `.olean`,
`.ilean`, and PDF/TeX build artifacts are not versioned.

### Repository map / 目录说明

- `Research/NoiseSelectedRectification/`: current pure-analysis formalization,
  claim boundaries, and the companion manuscript sources.
- `Research/CommutatorSafeChannelFreezing/`,
  `Research/FlowOEExpertAggregation/`, and
  `Research/StratifiedChemicalTransport/`: independent formal research lines.
- `FlowA/` and `FlowAArchitectureProofs.lean`: architecture-contract evidence
  and the top-level Lean library entrypoints.
- `todo.json`: active proof-order and publication gate.  Read it before
  extending a theorem or promoting a claim.

### Reproducibility boundary / 可复现性边界

`lake build` checks the declarations listed in `lakefile.lean`; it does not
by itself establish every narrative statement in the Markdown notes or paper
drafts.  Treat the Lean theorem statements and their imports as the formal
claim boundary, and use the local `todo.json`/claim-ledger documents to see
which analytic bridges remain open.

The active pure-mathematics route is
[`Research/NoiseSelectedRectification/todo.json`](Research/NoiseSelectedRectification/todo.json).
The current independent-claim screening, literature comparisons, excluded
directions, and proof-order decision are recorded in
[`Research/NoiseSelectedRectification/MATHEMATICAL_DIRECTION_REVIEW_20260806.md`](Research/NoiseSelectedRectification/MATHEMATICAL_DIRECTION_REVIEW_20260806.md).
The active statement-level hostile prior-art gate is
[`Research/NoiseSelectedRectification/P1_STATEMENT_LEVEL_PRIOR_ART_MATRIX_20260806.md`](Research/NoiseSelectedRectification/P1_STATEMENT_LEVEL_PRIOR_ART_MATRIX_20260806.md);
it records which regular coarea, residual-posterior, noncompact Laplace, and
singular-learning results would collapse the P1 claim if the final theorem
were stated too weakly.
Its active target is deliberately narrower than a general polar-flow theory:
prove a posterior-law theorem for small-noise Gaussian inversion on
nonproper, countably stratified fibres with variable normal codimension,
derived geometric tightness, and explicit sharpness.  It must be stated
entirely in probability, analysis, and geometric asymptotics language; it has
no AI, model, or empirical claim.

Generator, nonlinear semigroup, Brenier-selection, and annealing statements
are deferred to a second paper and may be promoted only after an actual
small-refresh graph limit and an operator-level prior-art comparison.  The
root [`todo.json`](todo.json) is the navigation and publication gate.
The current concrete positive theorem package is
[`Research/NoiseSelectedRectification/P1_PERIODIC_PUBLICATION_PACKAGE.md`](Research/NoiseSelectedRectification/P1_PERIODIC_PUBLICATION_PACKAGE.md):
it bundles the Lean-certified periodic mixed-codimension posterior-law
witness and the escaping posterior non-tightness sharpness result.  It is a
stable auditable result, not the still-open general P1 theorem.

The current claim boundary is stated compactly in
[`Research/NoiseSelectedRectification/M4M5TheoremBoundary.md`](Research/NoiseSelectedRectification/M4M5TheoremBoundary.md):
the fixed-positive-refresh preterminal dynamic-plan theorem is supported;
the full zero-refresh, terminal, and deterministic-RLF conclusions are not.
The companion
[`Research/NoiseSelectedRectification/SubmissionClaimLedger.md`](Research/NoiseSelectedRectification/SubmissionClaimLedger.md)
separates the propositions that may be reported with their exact qualifiers
from the stronger claims that remain prohibited.
[`Research/NoiseSelectedRectification/O3O4DependencyAcceptance.md`](Research/NoiseSelectedRectification/O3O4DependencyAcceptance.md)
records the non-negotiable terminal dynamic-plan, RLF, and proof-package
gates that remain after the active posterior-law route closes.
For the active O2 geometry route, the derivative-derived local Gram and
normal-coordinate construction is certified in
[`O2FiniteDimensionalSubmersionNormalBoundary.md`](Research/NoiseSelectedRectification/O2FiniteDimensionalSubmersionNormalBoundary.md),
[`O2MeasurableNormalCoordinatesBoundary.md`](Research/NoiseSelectedRectification/O2MeasurableNormalCoordinatesBoundary.md),
and the arbitrary finite-output coefficient record
[`O2ArbitraryFiniteOutputNormalGramBoundary.md`](Research/NoiseSelectedRectification/O2ArbitraryFiniteOutputNormalGramBoundary.md).
The fixed-codimension-two frame slice is retained in
[`O2BorelOrthonormalNormalFrameBoundary.md`](Research/NoiseSelectedRectification/O2BorelOrthonormalNormalFrameBoundary.md),
while its general fixed-finite-codimension successor is recorded in
[`O2GeneralBorelOrthonormalNormalFrameBoundary.md`](Research/NoiseSelectedRectification/O2GeneralBorelOrthonormalNormalFrameBoundary.md).
Compatible tubes, nonlinear coarea/disintegration, and the global posterior
law remain separate obligations.
The countable-atlas certificate deriving the allocated tail and literal
near-level complement decay from intrinsic geometry is documented in
[`O2IntrinsicEnergyAtlasCertificateBoundary.md`](Research/NoiseSelectedRectification/O2IntrinsicEnergyAtlasCertificateBoundary.md);
the derivative-linked specialization that proves its chartwise scale products
are real `sqrt(det(DF DF*))` factors is in
[`O2DerivativeLinkedEnergyAtlasBoundary.md`](Research/NoiseSelectedRectification/O2DerivativeLinkedEnergyAtlasBoundary.md);
the conditional local square-chart COV bridge is recorded in
[`O2LocalNormalChartCoVBoundary.md`](Research/NoiseSelectedRectification/O2LocalNormalChartCoVBoundary.md).
The normalization needed to read that COV factor as a literal Hausdorff
`pi/J` coefficient is separately certified in the explicit arc-length,
unit-normal planar tube
[`P1PlanarHausdorffNormalizedTube.lean`](Research/NoiseSelectedRectification/P1PlanarHausdorffNormalizedTube.lean).
It proves the zero-normal Jacobian is one and instantiates local COV without
an extra chart factor; the exact nonlinear extension boundary is documented in
[`O2HausdorffNormalizedTubeBoundary.md`](Research/NoiseSelectedRectification/O2HausdorffNormalizedTubeBoundary.md).
For a rank-deficient derivative, the trusted local replacement is
[`P1ProjectedDerivativeRankChart.lean`](Research/NoiseSelectedRectification/P1ProjectedDerivativeRankChart.lean): it projects to the actual derivative range, preserves the tangent kernel and normal metric, and obtains a projected-residual IFT chart.  It now recognizes the original fibre only under an explicit frozen-range membership hypothesis; without that hypothesis it remains deliberately not claimed to be an original-fibre chart or a coarea theorem.  By contrast, [`P1FiniteDimensionalSubmersionNormal.lean`](Research/NoiseSelectedRectification/P1FiniteDimensionalSubmersionNormal.lean) certifies original-fibre recognition on the local source of a full-rank submersion chart.
[`P1OrthogonalSubmersionProductChart.lean`](Research/NoiseSelectedRectification/P1OrthogonalSubmersionProductChart.lean)
strengthens that full-rank chart by using the orthogonal projection onto
`ker DF(x)` as its literal tangent coordinate.  Its derivative is proved to
be block-diagonal on tangent/normal directions, with the normal block equal
to the canonical restriction of `DF`; this is the local geometric source of
the rectangular Gram factor, not a coarea result by itself.
[`P1CountableLocalAtlasExtraction.lean`](Research/NoiseSelectedRectification/P1CountableLocalAtlasExtraction.lean)
then uses Lindelöf extraction to turn the full-rank Euclidean pointwise IFT
sources into a literal countable (also noncompact) cover.  It makes no
uniform-radius, Jacobian, or summability claim, so it cannot be used as a
surrogate for the remaining (G_q) geometry.
[`P1ProjectedFibreCompatibility.lean`](Research/NoiseSelectedRectification/P1ProjectedFibreCompatibility.lean)
now keeps the rank-deficient original-fibre gap explicit: it proves the
projected-fibre/original-fibre equality only under a named local compatibility
predicate (or a local factorization sufficient for it). The clean-fibre
implication needed to discharge that predicate is recorded, source-checked,
but remains an external differential-topology bridge in
[`O2ProjectedFibreEqualityBridge.md`](Research/NoiseSelectedRectification/O2ProjectedFibreEqualityBridge.md).
[`P1CleanStratumLocalGeometry.lean`](Research/NoiseSelectedRectification/P1CleanStratumLocalGeometry.lean)
then connects the active Borel normal frame to the rank-selected orthogonal
IFT chart and proves that the true normal block preserves the rectangular
coefficient \(\sqrt{\det((DF|_N)^*DF|_N)}\). Its original-fibre conclusion
still requires the explicit compatibility predicate; the missing
clean-embedded-fibre implication is isolated in
[`O2CleanStratumLocalGeometryBridge.md`](Research/NoiseSelectedRectification/O2CleanStratumLocalGeometryBridge.md).
[`P1CleanStratumLocalRecognition.lean`](Research/NoiseSelectedRectification/P1CleanStratumLocalRecognition.lean)
now promotes that literal normal block to a continuous linear equivalence
onto `range DF(x)` and preserves its exact Gram factor.  It additionally
proves original-fibre recognition throughout one IFT neighbourhood under a
directly checkable frozen affine-output closure; this is a genuine structured
special case, not a replacement for the still-external general clean-fibre
or tube/coarea theorem.
[`P1CleanFullFibreParametrization.lean`](Research/NoiseSelectedRectification/P1CleanFullFibreParametrization.lean)
adds a separate, exact chart-level adapter: when a local full-fibre proof
supplies one parametrization whose image is both the original and the frozen
projected fibre on the same neighbourhood, Lean derives the compatibility
certificate and reuses the rank-selected IFT recognition theorem.  It does
not derive those image equalities from generic cleanliness.
[`P1LocalEqualDimFibreTransition.lean`](Research/NoiseSelectedRectification/P1LocalEqualDimFibreTransition.lean)
now proves the finite-dimensional local transition step behind that adapter:
two explicit parametrizations related by a transition with invertible strict
derivative have one common local image. It exports the resulting
`LocalCleanFullFibreData`, but deliberately does not claim that bare tangent
equality constructs the parametrizations. The precise source/API boundary is
in
[`O2EqualDimFibreInclusionBoundary.md`](Research/NoiseSelectedRectification/O2EqualDimFibreInclusionBoundary.md).
[`P1CleanStratumProductTube.lean`](Research/NoiseSelectedRectification/P1CleanStratumProductTube.lean)
then shrinks the target of that actual IFT chart to a local inverse-product
tube whose zero-residual slice is the **original** fibre, while
[`P1RankSelectedProductCoV.lean`](Research/NoiseSelectedRectification/P1RankSelectedProductCoV.lean)
attaches the ordinary square COV identity to an explicitly ambientized
rank-selected chart.  A raw-residual profile still requires an explicit local
factorization through the projected residual; neither module claims an
intrinsic normal bundle or nonlinear coarea theorem.  The exact boundary is
recorded in
[`O2RankSelectedProductTubeCoVBridge.md`](Research/NoiseSelectedRectification/O2RankSelectedProductTubeCoVBridge.md).
[`P1CleanStratumBorelPivotAtlas.lean`](Research/NoiseSelectedRectification/P1CleanStratumBorelPivotAtlas.lean)
now makes the variable active-index issue explicit: finitely many Borel
pivot-pattern cells give fixed-index orthonormal normal frames for measurable
allocation.  They are deliberately not differentiated; smooth local frames
remain a separate tube-chart input.
The source-checked boundary between these local results and the still external
nonlinear coarea/fibre-disintegration theorem is recorded in
[`O2NonlinearCoareaDisintegrationProofBridge.md`](Research/NoiseSelectedRectification/O2NonlinearCoareaDisintegrationProofBridge.md).
The exact rank-​`r` local Gaussian coefficient and the additional
noncompact distortion/remainder fields required to turn that local identity
into a countable theorem are derived in
[`O2StratifiedNormalTubeAsymptoticBridge.md`](Research/NoiseSelectedRectification/O2StratifiedNormalTubeAsymptoticBridge.md).
For the radial countable-circle witness, the actual Gaussian-prior times
polar-chart-Jacobian supremum on each effective tube is formalized in
[`P1RadialFixedAtlasSourceDistortion.lean`](Research/NoiseSelectedRectification/P1RadialFixedAtlasSourceDistortion.lean),
alongside the distinct physical `(L+1)/a` and rescaled `(L+1)/a²` costs.
[`P1RadialFixedAtlasIntrinsicGq.lean`](Research/NoiseSelectedRectification/P1RadialFixedAtlasIntrinsicGq.lean)
then compares that source--chart budget with the radial circle coefficient and
proves a conservative
positive-family scalar intrinsic `G_q` term summable, using a certified normal
lower scale for the two reciprocal window costs. It does not treat its
posterior coefficient series as an input; it also proves the resulting term
controls the already integrated one-circle limiting profile up to a fixed
Gaussian constant.  [`P1RadialLiteralCoareaCoefficient.lean`](Research/NoiseSelectedRectification/P1RadialLiteralCoareaCoefficient.lean)
now derives that radial coefficient from the actual axis derivative, explicit
Euclidean circle length, and Gaussian density; its scope and the remaining
general normal-bundle/coarea bridge are recorded in
[`O2RadialLiteralPiOverJIdentification.md`](Research/NoiseSelectedRectification/O2RadialLiteralPiOverJIdentification.md)
and [`O2RadialIntrinsicGqBridge.md`](Research/NoiseSelectedRectification/O2RadialIntrinsicGqBridge.md).
The separate law-level bridge for **variable** codimension—requiring an
allocated normal trace, a cross-stratum incidence estimate, and a majorant
derived from the one displayed geometric integral—is
[`O2StratifiedPosteriorLawReassemblyBridge.md`](Research/NoiseSelectedRectification/O2StratifiedPosteriorLawReassemblyBridge.md).
The exact analytic derivation from that one `G_q` integral to the allocated
`N`-then-`epsilon` tail, higher-codimension suppression, and literal
near-level complement bound is recorded in
[`O2GeneralGqPosteriorLawProof.md`](Research/NoiseSelectedRectification/O2GeneralGqPosteriorLawProof.md). It is a conditional proof contract; the remaining task is to derive its clean-stratum geometry from `F`, not to supply a separate summability field.
[`O2P1TheoremLevelProof.md`](Research/NoiseSelectedRectification/O2P1TheoremLevelProof.md)
then gives the end-to-end theorem-level derivation under those exact
hypotheses, including the normal-coordinate Jacobian, the correct
rectangular Gram factor, allocation-trace reassembly, literal complement,
and posterior normalization. It is deliberately marked a proof blueprint
until a genuinely nonproper countable class is instantiated by literal
\(\pi/J\) geometry and physical trace/incidence estimates.
The exact countable measure-theoretic implication is now Lean-certified in
[`P1GqIntrinsicCellTail.lean`](Research/NoiseSelectedRectification/P1GqIntrinsicCellTail.lean):
for literal disjoint allocated cells, their masses are defined as restrictions
of one integrable `G_q` field, and Lean derives their `HasSum`, summability,
vanishing `N`-tail, and the uniform tail conclusion under a chart-derived
pointwise likelihood bound.  Its final adapter feeds this derived majorant
into the countable **variable-codimension** branch posterior and proves its
total-variation convergence. It does **not** construct the nonlinear field,
the allocation trace, cross-stratum incidence bound, or full physical normal
law on the stratified tube union.
The narrowed theorem class that combines these pieces with actual
finite-noise posterior measures is
[`P1CertifiedPhysicalAtlasTheorem.lean`](Research/NoiseSelectedRectification/P1CertifiedPhysicalAtlasTheorem.lean),
documented in
[`P1_CERTIFIED_PHYSICAL_ATLAS_THEOREM.md`](Research/NoiseSelectedRectification/P1_CERTIFIED_PHYSICAL_ATLAS_THEOREM.md).
It proves bounded-Lipschitz posterior-law convergence for any supplied
certified physical atlas, while keeping the construction of that atlas from
arbitrary clean fibres as the remaining O2 geometric problem.
For static atlas classes, it also derives the physical least-index allocation
directly from the certificate, so the posterior-law package no longer asks
for a duplicate allocation object unless the atlas genuinely moves with
epsilon.
[`P1SingleIntegralEnergyAtlasBridge.lean`](Research/NoiseSelectedRectification/P1SingleIntegralEnergyAtlasBridge.lean)
adds the noncompact bookkeeping in the permitted direction: one nonnegative
integrable geometric density on literal allocated cells **derives** the
countable masses, their summability, and their uniform tail; a separate,
literal low-energy cover derives the physical-complement decay. It has no
stored `Summable` envelope or proxy complement mass. The clean but escaping
map `F(x,y)=exp(-x^2)y` is formalized in
[`P1EscapedNearLevelObstruction.lean`](Research/NoiseSelectedRectification/P1EscapedNearLevelObstruction.lean),
including a regular derivative on the zero fibre and the failure of every
fixed-strip residual gap. Thus that cover/escape condition is necessary
additional geometry, not something coarea can infer.
[`P1NoncompactAtlasDerivedTail.lean`](Research/NoiseSelectedRectification/P1NoncompactAtlasDerivedTail.lean)
makes the tail usable in the actual small-noise order: a head selected from
the same one-integral geometry controls every chart mass on a certified
positive noise window and hence eventually as \(\epsilon\downarrow0\), while
the literal complement remains in the evidence identity. Given a separately
proved finite-head evidence lower bound, it also proves the normalized
posterior mass of that literal exterior vanishes; neither the lower bound nor
a `Summable` envelope is stored in the certificate. Its only retained
analytic premise is the chart-derived local coarea inequality, documented in
[`O2NoncompactAtlasDerivedTailBridge.md`](Research/NoiseSelectedRectification/O2NoncompactAtlasDerivedTailBridge.md).
[`O2SinusoidalNonproperWitness.md`](Research/NoiseSelectedRectification/O2SinusoidalNonproperWitness.md)
then supplies a supplemental exact `pi/J` countable-line model with periodic
near-level coverage. It demonstrates non-vacuity of this chain, but is not
the still-open general clean-fibre/coarea theorem.
[`P1PeriodicMixedCodimensionWitness.lean`](Research/NoiseSelectedRectification/P1PeriodicMixedCodimensionWitness.lean)
now combines the two witness-level difficulties in one smooth map:
`F(x,y)=(y*sin(pi*x), y*(y-1))` has a noncompact codimension-one sheet and a
countable codimension-two isolated family.  Its exact zero fibre, actual
derivative, sheet Gram factor, isolated determinant, normal forms, and
uniform local energy coercivity are Lean-certified.  The focused scope and
the still-unproved global allocation/likelihood steps are recorded in
[`O2PeriodicMixedCodimensionWitnessBridge.md`](Research/NoiseSelectedRectification/O2PeriodicMixedCodimensionWitnessBridge.md);
this is non-vacuity evidence, not a general coarea or posterior-law claim.
[`P1PeriodicMixedCodimensionPhysicalAllocation.lean`](Research/NoiseSelectedRectification/P1PeriodicMixedCodimensionPhysicalAllocation.lean)
now closes that witness's global geometric allocation step: the floor-selected
nearest-integer/sine inequality gives a literal sheet-plus-countable-isolated
physical tube cover of the `1/16` energy sublevel, and the complement has the
proved `1/16` energy gap.  The tube cells are Borel and pairwise disjoint; no
Gaussian evidence, tail, or posterior conclusion is inferred without further
analytic work.
[`P1PeriodicMixedCodimensionGaussianTail.lean`](Research/NoiseSelectedRectification/P1PeriodicMixedCodimensionGaussianTail.lean)
then supplies the first genuine posterior estimates for this nonproper
variable-codimension witness under its actual ambient Gaussian prior: an
explicit sheet evidence floor `2 * epsilon * exp (-15/8)`, exponential
literal-cemetery likelihood decay, and vanishing rescaled and normalized
cemetery mass.  It also derives summability of the actual indexed isolated
branch Gaussian amplitudes from `Equiv.intEquivNat` and lifts that envelope
to the real prior and finite-noise density on every physical box.  It
deliberately does **not** yet assert codimension-one selection, because the
countable isolated-*box mass* still needs a sharp `O(epsilon^2)` local
integral and posterior-law reassembly, rather than a `Summable` premise.
[`P1StratifiedTaggedPosteriorLaw.lean`](Research/NoiseSelectedRectification/P1StratifiedTaggedPosteriorLaw.lean)
then gives the abstract countable tagged-union/cemetery bounded-Lipschitz
reassembly step. It consumes the *derived* one-integral budget and requires
the actual local limits and literal physical reassembly rather than named
`Prop` placeholders. [`P1AllocationTracePartition.lean`](Research/NoiseSelectedRectification/P1AllocationTracePartition.lean)
now formalizes the Borel nonnegative a.e.-sum-one base-trace partition and
proves its exact coefficient reassembly; the trace-partitioned law adapter
uses that result directly. [`P1DisjointBaseCellTrace.lean`](Research/NoiseSelectedRectification/P1DisjointBaseCellTrace.lean)
and [`P1PhysicalBaseTraceAdapter.lean`](Research/NoiseSelectedRectification/P1PhysicalBaseTraceAdapter.lean)
now derive that partition from physical indicator cells and from a Borel
least-index allocation of an overlapping atlas; their exact scope is
recorded in [`O2PhysicalAtlasTraceBridge.md`](Research/NoiseSelectedRectification/O2PhysicalAtlasTraceBridge.md).
[`P1SaturatedTubeTrace.lean`](Research/NoiseSelectedRectification/P1SaturatedTubeTrace.lean)
also proves the exact normal-trace identity for a base-saturated injective
single tube chart. These modules still require the actual clean-fibre a.e.
chart cover and do not claim a nonlinear coarea construction or control
cross-chart incidence. The tagged-law module constructs a concrete
disjoint-union metric and its matching Borel sigma-algebra, and proves every
bounded-Lipschitz test measurable. [`P1StratifiedTaggedTopology.lean`](Research/NoiseSelectedRectification/P1StratifiedTaggedTopology.lean)
then proves the chart injections are measurable isometries and gives a Polish
instance when the selected chart metrics are nonempty, complete, and second
countable. [`P1StratifiedActualPosteriorLaw.lean`](Research/NoiseSelectedRectification/P1StratifiedActualPosteriorLaw.lean)
now closes the finite-law interface: it defines the normalized ambient
`withDensity` posterior, pushes it through one measurable tube/cemetery map,
and derives the tube-series plus literal-complement identity from a pairwise
disjoint Borel allocation. It also repairs the numerator type in the tagged
BL adapters: it is necessarily test-indexed, not one scalar shared by all
observables. These modules do not claim that fixed-codimension charts solve
the two variable-codimension geometric obligations.
[`P1VariableJacobianPosteriorLaw.lean`](Research/NoiseSelectedRectification/P1VariableJacobianPosteriorLaw.lean)
now closes a complementary explicit noncompact clean-fibre example:
`F(x,y)=exp(-x)y` has a globally bijective nonlinear chart with nonconstant
Jacobian, and the formal proof transports the *ambient* normalized posterior
through that chart and the exact normal rescaling.  It proves convergence for
every bounded continuous rescaled-coordinate test against the literal
`pi/J` limit density, and separately proves the epsilon-dependent
de-rescaling step back to a named ambient probability measure supported on
the clean fibre.  This is a single-map theorem with no countable atlas or
variable-codimension incidence; it does not close general O2.
Its companion [`P1VariableJacobianTubeChart.lean`](Research/NoiseSelectedRectification/P1VariableJacobianTubeChart.lean)
now also verifies the entire displayed one-chart `G_q` field for this same
map: the raw ambient normal form has exact scale `exp(-s)`, zero remainder,
unit overlap, and a source/chart distortion proved as a genuine supremum
equal to one.  For every natural `q`, the resulting field is decomposed into
four shifted Gaussian densities and is integrable; `q=8` clears the
`d=2,m=1` dimensional gate.  This is a derived noncompact one-chart
instantiation, not a countable-atlas/coarea theorem.
For the explicit mixed-rank polynomial witness, the former selected-tube gap
is closed at the law level in
[`P1MixedCodimensionFullRescaledLaw.lean`](Research/NoiseSelectedRectification/P1MixedCodimensionFullRescaledLaw.lean): its complete physical posterior is now an explicit `withDensity` probability measure, whose measurable epsilon-dependent collapse map rescales the selected sheet and sends the literal complement to a declared cemetery coordinate. The final theorem is convergence of those actual pushforward probability measures against every bounded-continuous/BL test, not merely convergence of an unnamed functional. It remains witness-level and does not assert the still-open general stratified coarea theorem.
[`P1MixedCodimensionPhysicalAllocation.lean`](Research/NoiseSelectedRectification/P1MixedCodimensionPhysicalAllocation.lean)
now strengthens the same witness at the missing tube-union boundary: it
allocates the overlapping sheet and isolated normal windows into literal
pairwise-disjoint Borel cells, proves each branch's fixed normal coordinate
eventually belongs to its physical owner, derives a genuine cemetery energy
gap, and reassembles the exact finite-noise `withDensity` law through those
three physical pieces. Its exact scope is recorded in
[`O2MixedCodimensionPhysicalAllocationBridge.md`](Research/NoiseSelectedRectification/O2MixedCodimensionPhysicalAllocationBridge.md).
The associated generator/selection gate is
[`Research/NoiseSelectedRectification/M6GeneratorSelectionDependencyBoundary.md`](Research/NoiseSelectedRectification/M6GeneratorSelectionDependencyBoundary.md):
the planar Gaussian calculation is certified, while every nonlinear
generator or Brenier-selection promotion remains explicitly dependent on the
M4/M5 closures.  In particular, its `c=0` derivative is the analytic
calibration of an exact positive-noise planar endpoint formula, not a
zero-refresh dynamic-plan or RLF construction.
Use
[`Research/NoiseSelectedRectification/THEOREM_LEVEL_PRIOR_ART_GATE.md`](Research/NoiseSelectedRectification/THEOREM_LEVEL_PRIOR_ART_GATE.md)
for the associated theorem-level literature boundary.

The technical record below is historical proof inventory.  It is useful for
dependencies and counterexamples, but does not enlarge the current theorem
claim or provide evidence of novelty.

## Historical proof inventory

- quotient safety, global finite-`L^p` Koopman continuity, automatic Bochner
  measurability, and the Cesaro tangent implication are Lean-certified;
- a nonlinear affine radial-twist family is Lean-certified as a global
  diffeomorphic transport-fibre family preserving the actual product standard
  Gaussian probability law; its
  one-parameter group, all-time pointwise integral equation, polynomial
  `L²` velocity, direct strong `L²` derivative of the genuine geometric
  trajectory at zero, and propagation of that derivative to every time by the
  exact Koopman group are Lean-certified; uniqueness of primitives also
  identifies the geometric displacement with both the Bochner primitive and
  the pointwise-integral `L²` class, without a point-evaluation shortcut;
  exact Gaussian MGF and radial-moment
  calculations also certify the actual integrals `16` and `768`; its
  candidate energy second variation is strictly negative, but a certified
  remote interpolation caustic makes the midpoint map noninjective at every
  nonzero amplitude, blocks every global inverse-map proof, and
  forces a localized core/tail endpoint argument;
- the caustic circle is nevertheless Lean-certified to be null under the
  exact Gaussian law; its exact radial tail probability and its decay faster
  than every algebraic order are Lean-certified, and the core is now proved
  globally injective under an explicit conservative small-angle threshold.
  On the exact core image, restricted change of variables and a uniformly
  positive inverse-Jacobian denominator are certified, as is the exact
  restricted Gaussian core-pushforward density. A separate theorem now proves
  that a positive-Gaussian-mass outside branch maps back into the exact core
  image, and the full pushforward is exactly the core density plus this outside
  contribution. Concrete planar Mehler kernels are certified, and the distinct
  positive-noise centre `G_(c,t)` now has its own derivative, core injectivity
  budget, and exact core/outside posterior-denominator split; the full
  denominator is strictly positive and finite at each fixed `c>0,t<1`, and
  the concrete vector velocity is an exact denominator-weighted branch
  mixture.
  A boundary-layer counterexample rules out a fixed-set endpoint-uniform lower
  bound and identifies the correct `epsilon=1-t` scale. The translated planar
  Gaussian mass, explicit core interior margin, and exact kernel-height/local-
  area cancellation now yield a nonsingular lower bound for the actual local
  core denominator. The matching local Bochner numerator is integrated with
  the same scale cancellation, gives a finite local contribution velocity,
  and leaves one explicit nonlocal core remainder rather than silently
  discarding it. A genuine radial midpoint calculation also proves that
  the outside/core likelihood multiplier tends to one, so OU noise does not
  erase the caustic branch automatically. The complete fixed-centre terminal
  quotient is closed at fixed positive noise. Separately, the actual
  positive-noise posterior field has a radius-budgeted local Picard solution,
  arbitrary restart-time solutions, and compact-ball uniqueness. Global
  preterminal continuation is reduced to a conditional first-moment bound:
  off the exact balance surface, controlled surjectivity, a target-dependent
  denominator, the genuine inner/tail quotient, and its uniform linear bound
  on compact parameter boxes are certified. At exact balance, an all-integer
  phase covering and an exhaustive core/good-phase/bad-tube posterior quotient
  are certified. Every earlier integer phase is now absorbed into an explicit
  target-adaptive core, the outer bad set is reduced to a remote positive
  Gaussian tail, one denominator neighbourhood survives uniformly on the
  balance strip, and the denominator and both remainder numerators have
  explicit radial Gaussian profiles. Their scalar quotient and one
  strip-uniform parameter choice now give a genuine `A+B||z||` conditional
  moment bound. A separate Lean counterexample proves that fixed-gap CM2 and
  this target-dependent CM3 strip still leave a transition region, so direct
  patching of those two domains is forbidden. The repaired CM4 geometry now
  selects a fresh phase preimage at the actual time, proves its quadratic
  source-radius budget and genuine local denominator lower bound, factors that
  lower bound into an explicit radial Gaussian profile, and proves a
  target-independent relative-gap/fixed-gap cover. The exhaustive transition
  quotient, compact-uniform numerator bounds, exponent selection, and one
  uniform `A+B||z||` pair are now combined with CM2 on every compact
  preterminal parameter box. Thus CM4 is closed. CM5 is also closed: genuine
  extendable segments have a common no-escape ball, agree on overlaps, possess
  a uniform endpoint modulus, and converge to a genuine segment at every
  limiting extendable time. The extendable-time set is therefore closed; true
  endpoint restart gives strict extension, its supremum equals `T`, and an
  actual posterior characteristic exists on every compact `[0,T]` with
  `T<1`. `RadialTwistPosteriorPreterminalCharacteristic.lean` packages these
  segments into a compatible projective family, constructs its single curve
  on `[0,1)`, proves the true integral equation at every preterminal time, and
  proves uniqueness, so later endpoint work cannot silently choose unrelated
  solutions at different horizons. This is preterminal continuation, not
  terminal integrability. A new terminal-tube theorem derives an actual final
  residual window and propagates every genuine characteristic through it with
  the true quotient Lipschitz constant and Grönwall. A smooth counterexample
  proves why this still needs independent decay of the one-time entry mismatch;
  no endpoint convergence is claimed yet. For the
  distinct fixed-time `c -> 0` problem, the midpoint regular fiber over `(1,0)`
  is infinite, discrete, locally finite, completely countably enumerated, and
  has summable zero-noise scalar/vector branch weights. Its actual
  positive-noise root atoms satisfy a complete summable Tannery gate. At every
  actual root a genuine IFT chart, nonvanishing-Jacobian target box, compact
  source chart, and exact positive-refresh change-of-variables identity are
  now derived. On each such chart, exact likelihood-scale rescaling and
  dominated convergence identify the scalar branch weight. An exact vector
  numerator rescaling and arbitrary-root vector limit are also available.
  Explicit measurable half-period cells now give a pairwise-disjoint source
  partition and reduce the infinite scalar/vector sum to off-chart remainder
  decay plus one phase-uniform prelimit majorant. A genuine compact-gap theorem
  now proves that scalar likelihood
  and vector numerator vanish on every fixed compact source set disjoint from
  the target fiber, supplying the fixed-cell complement atom without hiding
  the `epsilon^-2` kernel height. Phase-safe neighborhoods and a simultaneous
  summable bound are still required. Explicit phase-safe compact neighborhoods
  are now constructed inside both the cell and IFT chart, and the true scalar
  and vector off-safe remainders are proved to vanish for every fixed phase.
  Actual cell-mass and kernel-height estimates now give one simultaneous
  summable scalar/vector majorant whenever `1/(n+1) <= c`. An exact two-regime
  theorem reduces the sole remaining infinite-family gate to the complementary
  small-noise regime. On its target-energy band the exact Jacobian lower bound,
  level uniqueness, zero-noise half-cell injectivity, measurability, and area
  formula are now closed. A formal diagonal spike proves that phasewise
  convergence plus the moderate regime cannot fill the remaining positive-noise
  OU-kernel comparison and band-complement output-gap gates. The
  caustic-circle side has an actual
  two-dimensional tube chart, an actual positive-refresh full-circle limit,
  a summable majorant over every physical integer phase, and a complete
  physical tube-series Tannery theorem. It now also has a measurable
  pairwise-disjoint source-tube decomposition and an
  exact full-integral split into the actual tube `tsum` plus its set-difference
  complement. The exact polar/affine change of variables now identifies every
  actual source summand with the proved normal-coordinate circle summand,
  including the required `dq = epsilon du` scale conversion. The integer
  source series is also reindexed exactly to the finite-negative-plus-positive
  Tannery series, so its actual finite-noise limit is now proved. Fixed compact
  noncaustic contributions vanish, and a logarithmically expanding source-tail
  schedule makes the actual complement tail `O(epsilon)`. A Lean counterexample
  rules out a positive gap on the original expanding complement because it
  contains the zero-centre origin; after a scale-matched low-energy widening,
  the retained bounded complement is `O(epsilon)`. An explicit disjoint
  origin-plus-all-integer adaptive cover now bounds the origin contribution by
  `O(epsilon)+O(-epsilon log epsilon)` and makes the added halo vanish. Exact
  polar and affine substitutions identify every adaptive source annulus with
  its normal-coordinate contribution; finite negative phases, zero-phase
  de-duplication, and the infinite positive tail are assembled into a genuine
  all-integer Tannery theorem. Consequently the adaptive tube-union integral
  and the proof-selected physical series have vanishing difference. A global
  high-energy complement bound then closes the actual full-source theorem
  `epsilon * posteriorDenominatorReal pi (epsilon^2) (1/2) 0` to the explicit
  positive all-circle limit. Together with the independently proved exact odd
  numerator cancellation, this closes the caustic-target posterior velocity;
  it does not close arbitrary regular observations or characteristic limits.
  A separate finite-stratum theorem now extracts the common noise power and
  proves the abstract codimension rule: among finitely many positive branches,
  minimum normal codimension dominates, ties mix by normalized coefficients,
  and higher codimension vanishes. It formally recovers circle-over-point
  dominance and records why a zero leading coefficient changes the selector;
  infinite families still require the independent tightness/Tannery gate.
  The countable extension now proves the corresponding selection law under an
  explicit summable uniform majorant, including controlled branch remainders,
  proves Banach-valued posterior barycenter convergence under an independent
  summable numerator majorant, and formally reuses the spike obstruction when
  tightness is removed. `CleanStratumGaussianLocalization.lean` now supplies a
  reusable product-chart DCT/Fubini localization theorem, the exact
  codimension-one normal coefficient, and a countable clean-chart interface
  that derives the selector inputs from integrable chart envelopes. This is a
  genuine geometric-to-analytic bridge; instantiating its cross-chart
  summability for the actual radial phase cells remains open.
  `EndpointODEStability.lean` certifies the
  standard final implication from a vanishing common `L¹` envelope for
  advected velocity error to endpoint convergence, but the radial posterior
  has not yet supplied those hypotheses. Thus these facts support—but do not
  yet prove—the law-based weak generator;
- for the explicit radial flow, the weak continuity equation is Lean-certified
  for bounded globally Lipschitz `C¹` tests by a genuine dominated-convergence
  argument; this is an inhabited law-level witness, not yet the
  OU-rectification weak endpoint or an RLF uniqueness theorem;
- a coupled quartic target has a quantified beyond-all-orders bad tail, while
  the proposed gradient-map candidate generator cancels algebraically at all
  amplitudes;
- moments, bare smoothness, and conditional-expectation contraction have been
  refuted as sufficient for the endpoint-uniform `o(c)` remainder;
- a handwritten UGD theorem is now available on an explicit nonlinear
  classical core (SPD-affine plus compactly supported `C^6` gradient
  perturbations), with an integrated `O(c^2)` heat-quotient remainder; the
  next gates are formal/stress-test promotion, the OU-contracted inverse-map
  comparison, moving characteristics, and endpoint-ODE differentiation.
  Its scalar endpoint scaling and sharp boundary-split feasibility algebra are
  Lean-certified in `EndpointUniformRemainder.lean`; the analytic heat-semigroup
  hypotheses themselves remain handwritten and open.

These are F0/F1 dependency and falsification results, not a completed Flow
Theory or a novelty claim. The exact theorem-status and assumption boundaries
are maintained in
[`Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md`](Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md).
The stricter theorem-level comparison in
[`Research/NoiseSelectedRectification/THEOREM_LEVEL_PRIOR_ART_GATE.md`](Research/NoiseSelectedRectification/THEOREM_LEVEL_PRIOR_ART_GATE.md)
classifies the present Koopman propagation, explicit weak law, Gaussian tails,
conditional-velocity infrastructure, and restricted Jacobian gate as covered
mathematics. The unresolved research boundary now starts at whole-branch
posterior control and integrated endpoint-velocity identification, and extends
through strict entire-sequence polar selection; `unresolved` is not a novelty
claim.

Within the radial endpoint route, the nonlocal **core** numerator now has both
a fixed-parameter relative tail estimate and a certified terminal schedule
`R(epsilon)=epsilon^(-1/2)`.  The normalized annular contribution tends to zero
at the contracted centre while its physical chart stays inside the core.  This
does not yet assemble the full fixed-centre posterior quotient or promote it
along actual rectification characteristics.  The precise statement and those
remaining limitations are recorded in
[`Research/NoiseSelectedRectification/CORE_ANNULUS_NUMERATOR_TAIL.md`](Research/NoiseSelectedRectification/CORE_ANNULUS_NUMERATOR_TAIL.md).

[`Research/NoiseSelectedRectification/todo.json`](Research/NoiseSelectedRectification/todo.json)
is the authoritative OU/Gaussian route into that theory. The other three
programmes are retained as archived calibration and counterexample sources,
not coequal headline programmes. FlowA remains a secondary application and
falsification testbed; proved mathematics, design inference, and empirical
pharmacology evidence are separate claim layers:

- [`Research/CommutatorSafeChannelFreezing/todo.json`](Research/CommutatorSafeChannelFreezing/todo.json)
  for quantitative Frobenius-Ulam stability of almost-involutive
  distributions;
- [`Research/FlowOEExpertAggregation/todo.json`](Research/FlowOEExpertAggregation/todo.json)
  for canonical barycentric viable dynamics on Whitney-stratified singular
  sets;
- [`Research/StratifiedChemicalTransport/todo.json`](Research/StratifiedChemicalTransport/todo.json)
  for Brenier-Monge transport on variable-dimensional stratified spaces.

Each route treats a prior theorem or a verified counterexample as a legitimate
research outcome.  None may claim novelty until its recurring prior-art gate
has compared full theorem hypotheses rather than titles or abstracts. The four
routes are not intended to be combined into one paper; each must independently
matter to its home mathematical field.

The four-route cycle is complete; it did not manufacture four grand theorems.
Route 1 produced the positive result: exact Gaussian rectification reduces to
orthogonal spectral blocks, the physical-noise gap is at least
`c*sin(theta)/4`, and unbounded tail noise mass selects the Brenier identity
along the full sequence for every finite spectral product. A recursively
constructed, strictly positive summable schedule gives the matching sharp
nonselection orbit, whose angle stays at least half its initial value. Route 2
proved the exact subcritical/critical/supercritical amplitude-frequency law,
but the surviving critical object is a standard Fourier/microlocal defect
measure, so the pure-mathematics route is parked. Route 3 classified the finite
minimal memory exactly: the cross needs two phase classes and the Y-junction
needs three, while the abstract quotient is already covered by
lumpability/probabilistic bisimulation theory. Route 4 proved objective-margin
stability and an arbitrarily small zero-margin branch-switching counterexample
on an explicit integral transport polytope; finite LP sensitivity subsumes the
abstract result. All promoted Lean theorems and counterexamples build without
`sorry` or project-defined axioms. See the root [`todo.json`](todo.json) for
the exact boundaries.

This directory contains a small Lean4 formalization of the current FlowA /
FlowoE research architecture.

It proves architecture-level feasibility properties:

- the flow-matching mainline can run as a standalone core;
- the multi-channel Flow Matching mainline keeps ownership of the controlled
  ODE;
- every metric family has at least one owning expert / mechanism package;
- every formal metric family is backed by the checked-in
  `configs/mechanisms/flowa_metric_family_bundles.json` mechanism family at the
  contract level;
- mirrored implementation mechanisms have explicit Flow-oE write targets such
  as `conditioning_context`, `pair_chemical_probabilities`, `metric_panels`, or
  `claim_rows`;
- experts can be trained as standalone modules while importing the mainline util
  contract;
- expert hooks re-enter the same generated ligand-in-pocket object;
- adaptive reflow can change ODE conditions, inject restart bias from the
  previous result, and freeze declared channels without replacing the ODE
  mainline;
- model-internal mechanisms and inference-external mechanisms are separate
  surfaces;
- target-disjoint input contracts and train/inference evidence separation are
  explicit assumptions of the architecture.
- the current enhanced next-retrain dataset satisfies a generated
  training-data significance certificate: non-toy row/scaffold/target scale,
  zero train/dev target/homology/scaffold/SMILES overlap, positive and negative
  supervision for QED/GNINA/PoseBusters families, clean sampled structure
  evidence, required mechanism coverage, required loss coverage, and expert-loop
  readiness.
- claim-producing governance mechanisms are not model-internal experts.
- the current Flow Matching implementation has an explicit contract for:
  pocket-conditioned coordinate source `x0`, `x_t` interpolation, velocity
  endpoint prediction, atom/charge/pair probability paths, raw versus projected
  pair-chemical states, quantized channel clocks, Heun correction ownership,
  expert-delta clock reuse, adaptive freeze behavior, and the shared
  training/sampling pair transition.
- model inference is a first-class contract: pocket-only count/composition
  priors, replay-safe deterministic mode, pocket-spread initialization, shared
  `sample_flow` delegation, integrated charge and pair states, terminal
  semantic materialization, topology ledgers, sidecar boundaries, and fixed
  denominator visibility are all represented explicitly.

The dedicated `FlowA/HybridReflowEffectiveness.lean` module strengthens that
contract into an executable mathematical and diagnostic model:

- one inference round is one hybrid initial-value solve, even when Heun
  evaluates the right-hand side twice per numerical step;
- `R` adaptive-reflow rounds produce exactly `R` solves and `R + 1` boundary
  states;
- a changed deterministic endpoint requires a changed source or condition;
- a routed but unconsumed expert is provably null at the sampler boundary;
- an unchanged or frozen semantic observable cannot improve a deterministic
  metric that factors through it;
- proxy improvement does not imply true-metric improvement without an
  order-preserving calibration contract (the file contains a constructive
  reversal counterexample);
- materialization is a necessary upstream condition for the full endpoint
  metric conjunction, so downstream metric coverage cannot repair upstream
  graph failure;
- a `CertifiedRoundGain` requires same-object, condition/source-change,
  expert-consumption, semantic-change, fixed-denominator, evaluability, strict
  target-gain, and no-regression evidence;
- the recorded `58/64` historical PoseBusters panel and semantic-decoder metrics
  are formalized with their evidence boundaries: neither closes the missing
  current-route endpoint claim.
- the latest bounded training probe is formalized as a diagnostic witness: all
  12 mechanism adapters reported consumed effects, but the Flow-oE router was
  disabled and emitted zero routes; two teacher-backed losses were disabled for
  missing labels. Because the probe contains only two optimizer updates, it is
  explicitly not endpoint-effectiveness evidence.
- the target-disjoint GNINA calibration is formalized separately: zero target
  overlap is satisfied, but MAE `1.7714` exceeds the `1.5` admission threshold
  and there are zero within-target ranking pairs, so guidance and claim readiness
  remain false.

These results make metric stalls actionable. The generic theorems cover
unchanged source/condition, routed-but-unconsumed expert output, frozen target
observable, uncalibrated proxy, and upstream materialization failure. Generated
facts additionally witness a disabled/zero-route router, missing teacher
supervision, a non-admissible GNINA proxy, and a missing fresh current-route
panel in the linked artifacts. They are necessary-condition diagnostics, not a
claim that every cause is active in every run.

It does **not** prove that QED, GNINA, or PoseBusters will improve. Those are
empirical claims and must be shown by target-disjoint metric panels. The proof is
intended to prevent architecture drift: when a metric regresses, the metric
family should route to its owning mechanism package before duplicating logic in
the FlowA mainline.

This Lean project is also a diagnostic layer, not a decorative proof layer.
`MethodologyObligation` and the diagnostic theorems intentionally prove that the
current methodology still has active blockers: target-disjoint panels are still
required, the Lean mirror can drift from Python/config sources, Flow Matching
contract soundness does not prove valid molecule distributions, empirical metric
success is unproven by Lean, postprocess-assisted outputs must be reported
separately from raw model outputs, external metric feedback needs claim-gate
boundaries, and inference runtime contracts are not wet-lab evidence. The audit
CLI exports these as `diagnostic_coverage` and `research_gaps`.
Accordingly, `ready=true` means the formal contract is buildable and mapped to
mechanism bundles; `methodology_ready=false` and `claim_ready=false` remain the
expected current status until those research blockers are closed with empirical
evidence and implementation alignment.

The A6 update mirrors implemented FlowoE runtime interfaces, not only the
high-level architecture idea:

- `FlowOERouter` consumes runtime state and emits both metric-family routes and
  channel routes.
- `FlowOEExpertAdapter` consumes one shared ligand-in-pocket context, rejects
  private candidate state, and writes only declared A1 channel deltas.
- route payloads from legacy maps, runtime `routes`, runtime `channel_routes`,
  `routes_by_metric_family`, and executable `channel_weights_by_metric_family`
  are represented as formal route views.
- sparse router semantics are explicit: non-routed top-k experts have zero
  weight, while missing route evidence remains a separate default path.
- top-level channel weights override context route weights, preventing double
  scaling between `adapter.forward()` and `run_flowoe_expert_adapters()`.
- `FlowOEJointIntegrator` accepts expert deltas, router weights, hard
  feasibility masks, frozen channels, and residual norms; it prioritizes
  chemistry/materialization feasibility, checks conflicts against all accepted
  higher-priority proposals, clips residual budgets, and keeps diagnostics out
  of gradients.
- the training objective boundary remains diagnostics-only unless explicit
  supervised conflict-resolution targets are available.
- metric regression now formally maps to a usable expert, a configured
  mechanism bundle, and the objective-boundary contract.
- the proof now also mirrors concrete Python-facing names: router runtime
  symbols, expert adapter symbols, joint-integrator symbols, re-inference plan
  symbols, schema identifiers, and the default concrete adapter ids
  `materialization.graph_materialization`,
  `posebusters.pocket_spatial_envelope`, `binding_gnina.nci_contact`,
  `druglikeness.property_vectors`, and
  `druglikeness.functional_group_tokens`.

The proof is still a contract mirror, not a parser for Python or JSON. When
mechanism ids, metric bundles, or Flow-oE write targets change in code, update
`FlowAArchitectureProofs.lean` in the same change and run the audit CLI.
The training-data significance proof is stricter: regenerate it from checked
artifacts instead of editing facts by hand:

```bash
source ../../tools/pocket311_env.sh
export PYTHONPATH="$(cd ../.. && pwd)"
python ../../scripts/build_lean_training_data_significance_certificate.py
lake build
```

The generated certificate is:

- `certificates/current_training_data_significance.json`
- `FlowA/CurrentTrainingDataSignificance.lean`

Its main theorem is
`FlowA.current_training_data_has_unknown_pocket_learnability_evidence`.  This
means the data satisfies formal sufficient conditions for mechanism-backed
training on unknown pockets; it is not an empirical endpoint-performance claim.
The audit CLI now checks the Lean `MechanismId` constructors against
`configs/mechanisms/flowa_metric_family_bundles.json` by normalized mechanism
id, and reports `formal_mechanism_id_not_mirrored_from_config` or
`formal_mechanism_id_not_backed_by_config` when that mirror drifts.
When `configs/mechanisms/flowoe_expert_registry.json` is present, the same audit
also checks that registered Flow-oE expert mechanism ids are both mirrored in
Lean and backed by a metric-family bundle.
The audit also imports the Python Flow-oE router/adapter runtime surfaces and
checks `DEFAULT_METRIC_FAMILIES` plus adapter A1 channel ids against Lean
`MetricFamily` and `FlowChannel`; drift is reported as explicit
`flowoe_python_*_not_mirrored_in_lean` or stale Lean mirror gaps.
The JSON/Markdown audit records these successful checks in
`closed_alignment_checks`, so the report separates unresolved methodology
blockers from implementation mirrors that are already code-verified.

Hybrid-reflow metric facts are also generated rather than copied into proofs:

```bash
source ../../tools/pocket311_env.sh
export PYTHONPATH="$(cd ../.. && pwd)"
python ../../scripts/build_lean_hybrid_reflow_evidence_certificate.py
lake build
```

This writes:

- `certificates/current_hybrid_reflow_evidence.json`, including SHA-256 hashes
  of the historical endpoint panel, semantic-expert metrics, and active plan;
- `FlowA/CurrentHybridReflowEvidence.lean`, containing only the generated facts
  consumed by `FlowA/HybridReflowEffectiveness.lean`.

The generator fails closed on absent or inconsistent metric fields. Evidence
classification remains conservative: the historical panel is not current,
target-disjoint, or raw-model-only evidence, and the semantic-decoder panel is
not an end-to-end pocket-generation result.

The same applies to Flow Matching internals. If `build_flow_corruption_state`,
`MultirateSchedule`, `sample_de_novo_flow`, `scalar_flow_step`, channel residual
payload handling, or adaptive reflow freeze semantics change, update the Flow
Matching contract section in Lean.

Inference runtime changes have the same status. If de novo initialization,
deterministic replay, receptor-clash projection, semantic materialization,
formal-charge projection, pair-chemical ledgers, PDE/physical-descent sidecars,
external metric feedback, or denominator accounting changes, update the
inference contract section in Lean and rerun:

```bash
python scripts/flowa_audit_cli.py lean
```

Run from this directory:

```bash
lake build
```

Or run through the project audit CLI from the repository root:

```bash
python scripts/flowa_audit_cli.py lean
python scripts/flowa_audit_cli.py lean --no-build
```

The CLI route writes a fresh run directory under
`artifacts/research_progress/workspace/runs/`, including
`lean_contract_audit.json`, `LEAN_CONTRACT_AUDIT.md`, and the normalized
`research_run_record.json`.

The next `python scripts/flowa_audit_cli.py plan` run reads the latest
`lean_contract_audit.json` and converts `research_gaps` into
`formal_contract_actions` in the experiment plan.
