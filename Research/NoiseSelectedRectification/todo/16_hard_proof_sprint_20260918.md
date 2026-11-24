# Hard-proof sprint and Q2 delivery control (2026-09-18)

This file records the current execution constraint for the remaining TODO
work.  The objective is to maximise the chance of a defensible, theorem-level
mathematics paper within the one-week Q2 submission window by prioritising
hard, kernel-checked bridges over additional literature scanning.

## Parallel proof lanes

| Lane | Concrete obligation | Status | Acceptance evidence |
|---|---|---|---|
| G1-2/G2-1 | derive an allocated-to-actual-zero-slice image witness, or a sharp countermodel | `in_progress` | Lean theorem without `sorryAx`, trusted-boundary registration, ledger update |
| G2-2 | derive countable physical-charge transport under the weakest explicit summability hypotheses | `in_progress` | Lean theorem plus finite/countable aggregation audit |
| R7 | close the scalar moving-head deficit limit, or isolate an exact minimal missing hypothesis | `in_progress` (`priority_unverified`) | Lean asymptotic theorem or kernel-checked obstruction |

Agents may work concurrently because these obligations have separate files and
dependency edges.  A local theorem is promoted only after a fresh build and
trusted-boundary check; it does not promote G1--G4 or establish novelty,
firstness, Q2 fit, or submission readiness by itself.

## Execution rule

While a long build is running, continue independent proof lanes, blueprint
updates, and obstruction checks.  Do not wait on an unfinished build before
starting the next atomic proof.  Every completed atom must record its exact
hypotheses, predecessor edge, validation command, and any remaining parent
gate in `05_execution_ledger.md`.

## Current reproducibility baseline

On 2026-09-18 the repository passed:

```text
lake build FlowAArchitectureProofs                 (9470 jobs)
lake env lean scripts/NSRTrustedBoundary.lean      (12525 declarations)
python3 scripts/NSRAuditCoverage.py                (339 cited, 822 closure, 0 missing, 0 uncovered)
```

Baseline refresh (2026-09-18): after registering the R7 second-half
boundary-layer and measurable owner-index atoms, the replay is 9474 jobs, the
trusted boundary is 12536 declarations, and coverage is 343 cited / 826
closure with zero missing or uncovered sources.  These figures document
verification scope only; R7 remains `priority_unverified` until the complete
moving-head bridge is closed.

These are reproducibility checks only.  They do not close the unresolved
allocated-image, global charge, or R7 moving-head obligations.

### 2026-09-18 — G3-2 finite-support source obstruction

`P3TwoPointCenteredSourceObstruction20260918.lean` adds a kernel-checked
two-atom centered-source calculation: the normalized source is exactly
`1/(8 ε²)`, hence has no finite bound along `ε=(n+1)⁻¹`.  This sharpens the
existing scalar envelope obstruction while remaining explicitly outside the
NSR-S allocation; G3-2 stays blocked until an NSR-S-specific cancellation or
rescaling is proved.

## 2026-09-18 — G1-2 physical-base window-image composition

`G1_2AllocatedPhysicalBaseWindowImage20260918.lean` now composes the exact
canonical physical-base/zero-fibre restriction with the fixed-source
common-window pullback. Its explicit image-subset certificate is the remaining
geometric input; no generic allocation-to-image claim is made. G1-2/G2-1
remain `in_progress`.

## 2026-09-18 — G2-1 directional owner/window area bridge

`G2_1DirectionalOwnerWindowAreaBridge20260918.lean` closes the conditional
zero-fibre restriction/image atom: local area geometry supplies image⊆fibre,
and explicit owner-cell plus normal-window inclusions identify the physical
base with the actual slice image. Generic allocation does not supply those
inclusions; G2-1 stays `in_progress`.

## 2026-09-18 — G2-2 canonical residual-tail envelope bridge

Added `G2_2CanonicalResidualTailEnvelopeBridge20260918.lean`.  It transports
normalized posterior tail decay to the canonical residual after a finite
allocation head, using the proved shifted-union containment and canonical
cell geometry.  Local Gaussian envelope and allocated-to-actual-slice image
realization remain open.  Validation: FlowA replay 9477 jobs, trusted boundary
12538 declarations, coverage 345 cited / 828 closure, zero missing or
uncovered, and `git diff --check` passed.

### 2026-09-18 — R7 scalar moving-head bridge closed under explicit hypotheses

`R7MovingHeadFullDeficitDecay20260918.lean` now proves the complete literal
moving-head deficit tends to zero when the cutoff tends to infinity and the
second-half boundary integral tends to zero. The `L=n` corollary supplies that
second-half limit from the proved `2/T` estimate. This closes the scalar
split/assembly atom only; the physical normalizer and phase bridge remain
unproved, so R7 stays `priority_unverified`.

Latest verification refresh (2026-09-18, after R7 full-deficit and G1-2 image-interface atoms):
FlowA replay 9478 jobs; trusted boundary 12541 declarations; coverage 346 cited /
829 closure, with 0 missing and 0 uncovered sources. The new R7 theorem closes
full moving-head deficit decay only under its explicit root-sequence and
second-half hypotheses; it does not promote R7 to a general NSR-S theorem.

Latest verification refresh (2026-09-18, after G2-3 and G3-2 atoms):
FlowA replay 9481 jobs; trusted boundary 12551 declarations; coverage 349 cited /
832 closure, with 0 missing and 0 uncovered sources. G2-3 remains conditional on
canonical tail/image hypotheses; the G3-2 two-point obstruction is an abstract
majorant countermodel and is not an NSR-S instance.

Latest verification refresh (2026-09-18, after G2-1 directional bridge):
FlowA remains 9481 jobs; trusted boundary 12551 declarations; coverage 349
cited / 832 closure, with zero missing or uncovered sources. The new G2-1 atom
retains both directional image witnesses as explicit premises.

Latest verification refresh (2026-09-18, after G4 graph-closure atom): FlowA
replay 9482 jobs; trusted boundary 12553 declarations. The abstract G4 atom is
registered and sorry-free, but does not close the NSR-S energy/source/domain
bridge.

Latest verification refresh (2026-09-18): G1-2 chart-transition registration
brings the replay to 9483 jobs, trusted boundary to 12555 declarations, and
coverage to 350 cited / 834 closure, with zero missing or uncovered sources.

Latest baseline refresh (2026-09-18): 9483 FlowA jobs, 12555 trusted
VPSP declarations, 351 cited / 834 closure sources, and zero missing or
uncovered sources.

Latest verification refresh (2026-09-18): 9485 FlowA jobs, 12565 trusted
VPSP declarations, 352 cited / 836 closure sources, and zero missing or
uncovered sources. The new G3-1 static weak-PDE obstruction is explicitly an
abstract countermodel, not an NSR-S theorem.

## 2026-09-18 — G3-1 static-limit uniqueness obstruction

`P3StaticWeakPDENonuniquenessObstruction20260918.lean` is registered and
verified. It proves that identical fixed noise curves plus vanishing weak
residuals can admit two distinct scalar static limits. This sharpens the
missing-obligation record while remaining an abstract model, not an NSR-S
counterexample. Baseline: 9485 jobs / 12565 trusted declarations / 353 cited
and 836 closure sources, zero missing and uncovered.

Latest verification refresh (2026-09-18): 9488 FlowA jobs, 12576 trusted VPSP
declarations, and 354 cited / 838 closure sources, with zero missing or
uncovered sources. The G1-2 selector countermodel is abstract, while the G3-1
velocity bridge retains its conditional velocity hypothesis.

Coverage disposition refresh: `NSRAuditCoverage.py` now explicitly excludes the
retired duplicate P3 obstruction while retaining it in the audit snapshot.
Current coverage is 355 cited / 838 closure with zero missing or uncovered.

G2-2 actual-tail bridge (2026-09-18): the literal residual near-level tail is
now linked to the canonical residual allocated tail and shifted-cell union by
`G2_2ActualResidualNearLevelTailBridge20260918.lean`. The reverse inclusion
(allocated sources staying inside the near-level set) is recorded only as a
conditional theorem; no local Gaussian envelope or image-realization claim is
being promoted.

2026-09-19 hard-proof update: the scalar R7 normalizer limit
`K(n,1/2)-log(T_n) → log 4` is now kernel-checked from the full deficit and tail
atoms. The registered physical-normalizer identity is exact only for the
literal d=1, A=1 iterated model.

2026-09-19 replay refresh: 9491 FlowA jobs, 12584 trusted declarations, and
358 cited / 841 closure sources, with zero missing or uncovered sources.

2026-09-19 R7 hard-proof addition: registered the scaled scalar physical
normalizer limit obtained from the exact finite-scale bridge and the `log 4`
critical-root theorem. General NSR-S model identification remains open.

Latest 2026-09-19 baseline: 9492 FlowA jobs, 12585 trusted declarations, and
359 cited / 842 closure sources; zero missing or uncovered sources.

2026-09-19 fixed-matrix hard-proof update: exact determinant-scaled finite mass
identity registered; current replay 9493 jobs, trusted boundary 12598, coverage
360 cited / 843 closure, with zero missing or uncovered sources.

### 2026-09-19 — G2-1 countable assembly disjointness obstruction

`G2_1CountableAssemblyDisjointnessCountermodel20260919.lean` gives a
kernel-checked Dirac countermodel: measurable repeated cells have union mass
`1` while their countable mass sum is `∞`. Thus countable measurability and
covering do not replace pairwise-disjoint physical ownership in the global
area assembly. This is an abstract obstruction, not an NSR-S instance; G2-1
remains `in_progress` pending the actual image/coarea bridge.

### 2026-09-19 — R7 fixed-matrix moving-scale phase bridge

`R7FixedMatrixMovingScalePhaseBridge20260919.lean` proves the exact
inverse-determinant branch ratio for fixed invertible matrices under arbitrary
positive moving precision and moving centres, and therefore its immediate
limit. The atom is scoped to fixed matrices and does not promote the general
NSR-S phase/model identification. Replay: 9495 FlowA jobs, 12610 trusted
declarations, 362 cited / 845 closure sources, zero missing or uncovered.

### 2026-09-19 — G2-2 actual-tail mass transport

`G2_2ActualTailMassTransport20260919.lean` closes the one-way analytic
transport from canonical allocated residual-tail decay to the literal
near-level physical-tail decay using restricted-measure monotonicity and a
nonnegative integrable posterior.  No reverse inclusion is assumed; local
Gaussian envelope and actual image realization remain explicit parent gaps.

2026-09-19: registered and lake-built `P2AllocatedRectangleLocalCOVContainmentObstruction.lean`.
The full trusted-boundary command is blocked by pre-existing missing object
`G2_2ActualTailMassTransport20260919.olean`.

### 2026-09-19 — integrated G1-2/G2-2 replay

The actual-tail mass transport and local-COV containment obstruction are
kernel-checked and registered. Full replay: 9497 FlowA jobs, 12631 trusted
VPSP declarations, 363 cited / 847 closure sources, zero missing or uncovered.
The transport is one-way and conditional on canonical-tail decay; the
containment obstruction preserves the requirement for an explicit owned-source
certificate.

### 2026-09-19 — finite allocated slice refinement

`P2NSRSFiniteAllocatedSliceRectangleRefinement.lean` is registered and
kernel-checked. It gives exact finite rectangle disjointification and intrinsic
slice-measure additivity under explicit cover/support hypotheses. Replay:
9498 FlowA jobs, 12637 trusted declarations, 364 cited / 849 closure sources,
zero missing or uncovered. Ambient image/coarea obligations remain open.

### 2026-09-19 — G2-2 local-envelope actual-tail bridge

`G2_2ActualTailFromLocalGaussianEnvelope20260919.lean` now connects the
same-cell local Gaussian-envelope bound to the literal actual residual tail.
The composition uses intrinsic-cell summability and one-way subset transport;
actual allocation/image realization and unconditional envelope derivation stay
explicitly open.

Trusted-boundary refresh after this atom: 12641 VPSP declarations; coverage
366 cited / 850 closure, zero missing and uncovered. Full FlowA replay is left
to the parent integration pass.

### 2026-09-19 — G2-2 local envelope and R7 matrix monotonicity

`G2_2ActualTailFromLocalGaussianEnvelope20260919.lean` composes the explicit
local Gaussian envelope with canonical and actual-tail transport. It proves
actual-tail decay only under its named localization, envelope, integrability,
and normalization hypotheses. `R7GeneralMatrixSoftCutoffMonotonicity20260919.lean`
proves fixed-PSD soft-cutoff antitonicity. Replay: 9500 FlowA jobs, 12641
trusted declarations, 366 cited / 850 closure, zero missing or uncovered.

### 2026-09-19 — G2-3 observable tail-mass obstruction

The registered G2-3 atom shows that a scalar tail-mass limit cannot imply the
observable-wise BL discrepancy estimate without an explicit signed-measure
reassembly or domination premise.  It sharpens the remaining G2-3 interface;
no NSR-S counterexample is claimed.

### 2026-09-19 — G2-3 observable-tail obstruction and final baseline

`G2_3ObservableTailMassObstruction20260919.lean` records the exact logical
obstruction from scalar tail mass to observable-wise law/head control. Final
replay: 9502 FlowA jobs, 12644 trusted declarations, 368 cited / 852 closure,
zero missing or uncovered. G2-3 remains `in_progress`.

### 2026-09-19 — G2-3 tail-measure observable domination

The new conditional interface derives the observable-wise BL tail bound from
an explicit eventual measure decomposition and test integrability. It closes
the analytic implication once a genuine NSR-S tail measure is constructed;
that geometric/decomposition input remains open.

### 2026-09-19 — G2-3 observable mass interface and R7 quantitative bound

`G2_3ObservableMassFromTailMeasure20260919.lean` proves the conditional
unit-BL tail-measure estimate under explicit law/head decomposition. The R7
quantitative atom proves a reciprocal exponential soft-cutoff bound for fixed
positive-definite matrices. Final replay: 9504 FlowA jobs, 12647 trusted
declarations, 370 cited / 854 closure, zero missing or uncovered.

### 2026-09-19 — G2-3 conditional full BL reassembly

The tail-measure observable domination now composes with finite-head BL
reassembly to give a complete conditional full-law convergence theorem. The
missing NSR-S signed/positive tail-measure decomposition remains explicit.

Trusted boundary after conditional BL composition: 12650 VPSP declarations;
coverage 372 cited / 856 closure; zero missing and uncovered.

### 2026-09-19 — G2-3 conditional BL composition and R7 tail vanishing

`G2_3ConditionalBLFromTailMeasure20260919.lean` proves full BL convergence
from explicit finite-head convergence, eventual law/head/tail decomposition,
and vanishing tail mass. `R7GeneralMatrixSoftCutoffTailVanishing20260919.lean`
proves fixed-matrix soft-cutoff tail vanishing along diverging precision.
Replay: 9506 FlowA jobs, 12650 trusted declarations, 372 cited / 856 closure,
zero missing or uncovered.

### 2026-09-19 — G2-3 concrete tail-decomposition obstruction

A compact interval Dirac model now makes the decomposition gap explicit:
zero scalar tail mass coexists with a unit-BL discrepancy of one.  This is a
scoped obstruction, not an NSR-S counterexample.

### 2026-09-19 — G2-3 concrete obstruction and R7 soft branch ratio

`G2_3ConcreteTailDecompositionObstruction20260919.lean` gives an abstract
Dirac obstruction to deriving BL law/head control from scalar tail labels.
`R7FixedMatrixSoftBranchRatioConvergence20260919.lean` gives conditional
fixed-matrix branch-ratio convergence when soft factors tend to one. Replay:
9508 FlowA jobs, 12665 trusted declarations, 374 cited / 858 closure, zero
missing or uncovered.

### 2026-09-19 — R7 fixed-matrix hard/soft branch composition

`R7FixedMatrixHardSoftBranchComposition20260919.lean` combines multiplicative
soft-factor errors and additive hard-cutoff remainders into conditional branch
law convergence. Replay: 9509 FlowA jobs, 12668 trusted declarations, 375
cited / 859 closure, zero missing or uncovered.

### 2026-09-19 — G2-3 finite-tail bounded-observable corollary

The tail-measure BL interface now has a finite-measure corollary deriving all
bounded-test integrability obligations automatically on the tail side.

### 2026-09-19 — G2-3 finite-tail corollary and candidate audits

`G2_3BoundedObservableFiniteTailCorollary20260919.lean` simplifies the
conditional BL interface whenever the tail measure is finite. G1-2 and R7
candidate audits found no additional clean unregistered atoms. Replay: 9510
FlowA jobs, 12671 trusted declarations, 376 cited / 860 closure, zero missing
or uncovered.

### 2026-09-19 — G2-3 minimal finite-tail interface

The observable bridge is reduced to the minimal fixed-test assumptions:
finite tail measure, eventual law/head decomposition, and law/head test
integrability. NSR-S still lacks this decomposition contract.

### 2026-09-19 — G2-3 minimal finite-tail observable interface

`G2_3MinimalFiniteTailObservableInterface20260919.lean` minimizes the
conditional BL observable assumptions to eventual law=head+tail, finite tail
mass, and law/head test integrability. Replay: 9511 FlowA jobs, 12672 trusted
declarations, 377 cited / 861 closure, zero missing or uncovered.

### 2026-09-19 — G2-3 minimal conditional BL reassembly

The full conditional BL theorem is now available under only finite tail mass,
law/head decomposition and law/head test integrability (plus existing finite
head limits and vanishing tail mass). NSR-S decomposition remains open.

### 2026-09-19 — G2-3 minimal conditional BL reassembly

`G2_3MinimalConditionalBLReassembly20260919.lean` gives the shortest checked
conditional full-BL composition. Replay: 9512 FlowA jobs, 12673 trusted
declarations, 378 cited / 862 closure, zero missing or uncovered.

### 2026-09-19 — R7 direct fixed-matrix soft-cutoff limit

`R7GeneralMatrixSoftCutoffDirectLimit20260919.lean` proves direct soft-cutoff
vanishing from the determinant rearrangement bound for fixed positive-definite
matrices. Replay: 9513 FlowA jobs, 12675 trusted declarations, 379 cited / 863
closure, zero missing or uncovered.

### 2026-09-19 — G2-3 tail construction from head domination

A measure-subtraction atom identifies finite-head domination (`head ≤ law`)
as a sufficient minimal route to construct the missing tail measure. The
actual NSR-S domination remains unproved.

### 2026-09-19 — G2-3 tail measure from head domination

`G2_3TailMeasureFromHeadDomination20260919.lean` gives the canonical tail
measure and exact decomposition whenever finite head domination holds. Replay:
9514 FlowA jobs, 12676 trusted declarations, 380 cited / 864 closure, zero
missing or uncovered.

### 2026-09-19 — G2-3 tail-mass normalization bridge

The canonical subtraction tail now has a checked total-mass identity, reducing
vanishing tail mass to finite-head normalization once domination is available.

### 2026-09-19 — G2-3 normalization and R7 determinant decay

The tail normalization bridge and fixed inverse-Gram determinant cutoff decay
are registered and kernel-checked. Replay: 9516 FlowA jobs, 12679 trusted
declarations, 382 cited / 866 closure, zero missing or uncovered.

### 2026-09-19 — G2-3 exact tail criterion

The tail decomposition interface is now characterized iff by finite-head
measure domination, eliminating ambiguity about the minimal missing input.

## 2026-09-19 — integrated dissipation kernel

`G4IntegratedDissipationKernel20260919.lean` closes a reusable measure-level
atom: zero integral of an integrable squared operator norm implies almost
everywhere vanishing operator value, with an integrated energy-identity
corollary.  This remains conditional on the NSR-S energy identity and
integrability and does not change the blocked G4 parent gate.

## 2026-09-19 — R7 refined critical-root expansion

`R7CriticalRootSecondOrderRefinedAtom20260919.lean` proves the literal scalar
critical natural-cutoff expansion `T n = 2 n + log (2 n) + o(1)` from the exact
root equation and the existing root-scale convergence.  It is a stronger
second-order asymptotic within the explicit family, while the general NSR-S
phase bridge and posterior/TV conclusions remain open.

## 2026-09-19 — G2-3 sequence-level tail normalization

`G2_3HeadMassLimitTailVanishing20260919.lean` upgrades the pointwise tail-mass
identity to a sequence theorem: under finite-law probability, finite head
measures, and head domination, head mass tending to one forces canonical tail
mass tending to zero.  This is a reusable normalization atom, not an NSR-S
source-identification result; domination and head-mass convergence remain
open obligations.

### 2026-09-19 — R7 reciprocal critical-root scale

`R7CriticalRootReciprocalScale20260919.lean` composes the checked leading
root asymptotic with inversion and eventual root positivity to obtain the
kernel-checked normalization `n/T_n → 1/2`.  This is a literal fixed-scalar
natural-cutoff atom only; it does not close the general NSR-S moving-phase or
posterior bridge.  Evidence: `R7_CRITICAL_ROOT_RECIPROCAL_SCALE_EVIDENCE_20260919.md`.

## 2026-09-19 — asymptotic dissipation graph closure

`G4AsymptoticDissipationGraph20260919.lean` strengthens the integrated/graph
bridge: for a common continuous operator, convergent states, the exact
quadratic identity `E'ᵢ = -2‖A(uᵢ)‖²`, and `E'ᵢ → 0`, the limiting state lies in
the operator kernel. The norm convergence is kernel-checked by an explicit
order-topology squeeze. This remains conditional and does not supply the
NSR-S energy identity, operator realization, or weak PDE source limit.

### 2026-09-19 — logarithmic root-ratio correction

`R7CriticalRootLogRatioCorrection20260919.lean` records the continuous-log
composition of the checked critical-root ratio and its eventual-positive
difference form.  Composing the second-order root expansion supplies the
refined correction `log(T_n/(2n)) - log(2n)/(2n) → 0`.  This remains a scalar
normalizer-ratio input under the literal root equation and does not close the
moving NSR-S phase bridge.

### 2026-09-19 — allocated directional area composition

`G1_2AllocatedDirectionalAreaFormula20260919.lean` closes a new conditional
composition atom.  With explicit owner-cell and normal-window inclusions, the
physical zero-fibre restriction of one allocated rectangle has the checked
normal-Gram Hausdorff area formula.  A minimum-radius construction reconciles
the separate local area and zero-fibre witnesses.  The global source-to-owned
base certificate remains open, so this does not advance G1-2 to `passed`.

### 2026-09-19 — restricted-set sequence BL observable atom

`G2_3RestrictedSequenceBLObservable20260919.lean` composes exact measurable
restriction decomposition with the sequence BL estimate.  It is kernel-checked
and assumes only finite law, measurable `A n`, unit-BL test, and complement
real-tail-mass convergence.  It remains a conditional measure-level result;
NSR-S allocation and tail realization remain open.

## 2026-09-19 — exponentiated R7 counterterm atom

`R7CriticalRootExpCounterterm20260919.lean` adds a kernel-checked bridge from
the logarithmic second-order correction to the exponentiated counterterm
`exp(log(2*n)/(2*n))`.  Its scope is fixed scalar critical roots only; it does
not discharge the general moving-phase NSR-S obligation.

### 2026-09-19 — sequence-to-parametric BL bridge

`G2_3SequenceParametricBLBridge20260919.lean` adds a kernel-checked adapter
from full countable-exhaustion sequence BL convergence to the project’s
`BoundedLipschitzConverges` parameter interface whenever the truncation index
tends to infinity along `epsilon → 0+`.  The index-limit and NSR-S head
identification remain explicit upstream obligations.

### 2026-09-19 — R7 linearized exponent remainder

The new `R7CriticalRootExpLinearBound20260919.lean` atom converts the
quadratic exponential remainder into the explicit local bound
`|exp r_n - 1| ≤ 2|r_n|`; the right-hand side tends to zero from the existing
second-order log-ratio theorem.  This strengthens the fixed-scalar audit
surface without claiming a general NSR-S result.

### 2026-09-19 — G1-2 explicit three-channel weighted assembly error

`G1_2ThreeChannelWeightedError20260919.lean` adds a kernel-checked
three-channel common-range truncation bound.  With three explicit finite
`ENNReal` assemblies and nonnegative weights, intersecting the three
one-channel eventual estimates after an `ε/3` split yields a joint error below
`ε`; a companion theorem proves nonnegativity at every range.  Focused module
build, trusted-boundary replay, and audit coverage pass with no missing or
uncovered sources.  This remains a measure-level interface and does not close
the NSR-S ownership/source-image geometry gate.

### 2026-09-19 — R7 exact sign-ratio perturbation interface

`R7EscapeSignRatioPerturbationIdentity20260919.lean` isolates the exact
cross-error numerator in the two-sided normalized branch ratio.  Under explicit
positivity of the base and perturbed denominators, the ratio difference is
`(ePlus*B - A*eMinus)/((A+B+ePlus+eMinus)*(A+B))`.  This is a kernel-checked
finite algebra bridge for the bounded-Borel cutoff criterion; the analytic
uniform `o(M)` estimate and NSR-S coefficient identification remain open.

### 2026-09-19 — R7 quantitative sign-ratio perturbation bound

`R7EscapeSignRatioPerturbationBound20260919.lean` adds the quantitative
companion: separate absolute branch error budgets and an explicit positive
lower bound for the perturbed denominator imply the normalized ratio error
bound `(B*EPlus + A*EMinus)/((A+B)*L)`.  This remains a finite conditional
interface; it does not prove the analytic cutoff estimates or the NSR-S
identification.

### 2026-09-19 — R4 Voronoi midpoint partition

The new `R4CoalescingVoronoiHalfspaceAtom20260919.lean` closes an exact branch geometry node: for `l>0`, the nearest-contact tie convention is equivalent to the midpoint half-space `y≤l/2`, with strict second branch `l/2<y`. It is registered in the Lake roots and trusted-boundary imports, with no analytic or publication claim.

## 2026-09-19 authoritative replay refresh

All replay counts above are dated intermediate checkpoints. After the final
2026-09-19 registrations (including the three-channel weighted area error,
parametric BL adapters, R7 quantitative exponential bridge, escaped-sign ratio
identity, and R4 midpoint atom), the current-source replay is:

```text
lake build FlowAArchitectureProofs                 # 9559 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean      # 12792 declarations, exit 0
python3 scripts/NSRAuditCoverage.py                # 425 cited / 909 closure, 0 missing, 0 uncovered
git diff --check                                  # passed
```

These are registration/reproducibility checks only. Parent statuses remain
unchanged, and the conditional atoms retain their explicit hypotheses.

### 2026-09-19 — R4 Gaussian branch refinement

`R4CoalescingVoronoiGaussianBranchAtom20260919.lean` composes the midpoint
selector with the literal Gaussian envelope. Under `0 < l`, both half-space
formulas and both weighted formulas are exact and kernel-checked. This is the
smallest branchwise input needed before a measurable Iic/Ioi Gaussian split;
it does not evaluate those set integrals or establish any R4 limit law.

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R4CoalescingVoronoiGaussianBranchAtom20260919.lean
```

The replay passes without `sorryAx`; R4 remains `priority_unverified`.

### 2026-09-19 — R4 fixed-scale weighted denominator floor

`R4BranchAdaptedWeightedGaussianLowerMassAtom20260919.lean` exposes the
positive denominator estimate previously used internally by the probability
bridge: a common contact floor `μ>0` yields an explicit Gaussian lower mass at
every fixed `σ>0`, with the finite cap retained as an integrability witness.
The focused replay is kernel-checked and does not address moving-scale or
NSR-S identification.

### 2026-09-19 final registration replay

The final same-day replay after the latest R4/R7 registrations reports 9562
FlowA jobs, 12799 trusted-boundary declarations, and 428 cited versus 912
local sources with zero missing or uncovered citations. The new R4 Gaussian
branch/lower-mass atoms and R7 sign-ratio perturbation-bound atom remain
conditional/fixed-scale evidence; no parent gate or priority status changes.

### 2026-09-19 — R4 denominator sandwich atom

The lower-floor and upper-cap weighted Gaussian estimates are now composed in
`R4BranchAdaptedWeightedGaussianNormalizationBoundsAtom20260919.lean`, giving
an explicit positive finite fixed-scale normalization constant. This is a
reviewable proof-DAG edge for R4 coalescing contact, but remains conditional
and fixed-scale; it does not change the `priority_unverified` gate.

## R7 fixed-matrix determinant-weight composition (2026-09-19)

The new atom `R7FixedMatrixDeterminantWeightComposition20260919.lean` closes
an exact composition node for static anisotropic normal geometry. It proves
multiplicativity of inverse absolute determinant fibre weights under matrix
composition, the corresponding scaled Gaussian normalizer identity, and a
stagewise determinant-magnitude invariance corollary. It is registered in the
Lake manifest and trusted boundary. Scope remains fixed finite-dimensional
algebra; no moving phase or posterior claim is promoted.

### 2026-09-19 final R4/R7 extension replay

After the fixed-scale R4 normalization sandwich and fixed-matrix R7
 determinant-weight composition were registered, the final replay reports
9564 FlowA jobs, 12810 trusted declarations, and 430/914 coverage with zero
missing or uncovered citations. No parent gate or priority status is promoted.

### 2026-09-19 — R7 exact transformed-density composition

The new `R7FixedMatrixTransformedDensityIdentity20260919.lean` closes a
kernel-checked pointwise bridge from composed fixed normal matrices to the
transformed Gaussian density, and combines it with inverse absolute
determinant multiplicativity. It is registered in Lake and the trusted
boundary. This does not supply a measure-theoretic Jacobian or any moving
phase/posterior asymptotic, so R7 remains `priority_unverified`.

## 2026-09-19 — R4 half-space mass split atom

Added and registered `R4CoalescingVoronoiGaussianHalfspaceMassAtom20260919.lean`.
It gives exact `Iic (l/2)`/`Ioi (l/2)` Gaussian branch set-integral formulas
and recombination to whole-line mass under explicit fixed-scale assumptions.
Focused compile and no-`sorryAx` axiom reports passed. This strengthens the
R4 proof DAG but leaves the moving-scale bridge and priority gate open.

### 2026-09-19 latest R4/R7 replay

The transformed-density and half-space Gaussian mass registrations replay at
9566 jobs, 12818 trusted declarations, and 432/916 citation coverage with no
missing or uncovered sources. These remain local exact/fixed-scale atoms and
do not promote any parent gate or priority claim.

### 2026-09-19 — scalar-rescaling density edge

The registered `R7FixedMatrixScalarRescalingDensity20260919.lean` module adds
an exact matrix/precision rescaling edge to the R7 proof DAG. Its finite
pointwise statements are kernel checked without `sorryAx`; it provides no
moving-scale or posterior conclusion, so the R7 priority gate remains
`priority_unverified`.
### 2026-09-19 — R4 weighted Gaussian mass-ratio edge

Added and registered `R4BranchAdaptedWeightedGaussianMassRatioAtom20260919.lean`.
It converts the fixed-scale contact-floor/cap sandwich into an explicit bound
`set mass / total mass ≤ 2 M / μ` for every measurable window. The proof is
kernel checked without `sorryAx`; it supplies a quantitative branch-window
interface while leaving moving-scale identification and the R4 priority gate
open.

### 2026-09-19 final scalar/mass replay

The scalar-rescaling and weighted-mass-ratio registrations replay at 9568
jobs, 12828 trusted declarations, and 434/918 coverage with no missing or
uncovered sources. They remain exact local/fixed-scale evidence only.

### 2026-09-19 — R7 Jacobian compensation atom

Registered `R7FixedMatrixJacobianCompensatedNormalizer20260919.lean`. The
absolute determinant factor exactly cancels the fixed affine Gaussian's
inverse determinant mass; the precision-scaled compensated normalizer is
matrix-independent. The Lean kernel reports no `sorryAx`. This is not a
moving NSR-S change-of-variables theorem; R7 remains `priority_unverified`.

### 2026-09-19 — normalized R4 half-space split

Registered `R4CoalescingVoronoiGaussianNormalizedHalfspaceAtom20260919.lean`.
It combines the exact measurable midpoint partition with denominator positivity
to show normalized left/right branch masses sum to one. This remains a
fixed-scale conditional atom and does not close the moving-scale NSR-S bridge.

### 2026-09-19 repaired-atom final replay

The repaired R7 Jacobian compensator and R4 normalized half-space mass
registrations replay at 9570 jobs, 12840 trusted declarations, and 436/920
coverage with zero missing or uncovered sources. They remain fixed-scale local
atoms only.

### 2026-09-19 — normalized R4 window-probability bridge

Registered `R4BranchAdaptedNormalizedWindowProbabilityAtom20260919.lean`.
It identifies every measurable normalized branch-window mass with its literal
unnormalized mass ratio and transfers the explicit `2 M / μ` contact
floor/cap bound.  This remains fixed-scale conditional evidence; the R4
moving-scale bridge and `priority_unverified` status are unchanged.

### 2026-09-19 — R7 Jacobian-compensated scalar scaling

Registered `R7FixedMatrixJacobianCompensatedScaling20260919.lean`. The exact
pointwise identity `J(r • A,s)=|r|^q J(A,s*r^2)` follows from determinant
homogeneity and the quadratic Gram-energy atom. Kernel replay has no
`sorryAx`; this remains a fixed-matrix local interface and does not close the
moving-scale NSR-S bridge.

Post-registration replay for the compensated-scaling atom: 9572 FlowA jobs,
12843 trusted declarations, 438/922 audit coverage, zero missing or uncovered.

### 2026-09-19 final Jacobian-scaling replay

The current R4/R7 registration set replays at 9572 jobs, 12843 trusted
declarations, and 438/922 coverage with no missing or uncovered sources.
These are fixed-scale/local evidence atoms only.

### 2026-09-19 — integrated Jacobian-compensated scaling atom

Added `R7FixedMatrixJacobianCompensatedIntegralScaling20260919.lean`. It proves
exact integrated scalar covariance and its universal precision-scaled mass
corollary under explicit positivity and determinant hypotheses. The result is
registered and kernel-checked without `sorryAx`; no moving-scale NSR-S claim is
made.

### 2026-09-19 — R4 normalized partition atom

Added `R4BranchAdaptedNormalizedPartitionAtom20260919.lean`, proving finite
additivity for disjoint measurable normalized windows and the exact
window/complement partition identity under explicit floor/cap hypotheses.

### 2026-09-19 compensated-integral/partition replay

The current registration set replays at 9574 jobs, 12847 trusted declarations,
and 440/924 coverage with no missing or uncovered sources. These remain local
fixed-scale evidence atoms only.

### 2026-09-21 trusted-boundary normalization

The boundary import list was deduplicated and repaired, then replayed at 9576
jobs, 12857 declarations, and 440/926 coverage with zero missing or uncovered
sources. This is reproducibility maintenance only.

### 2026-09-21 — R7 Jacobian-compensated precision transport atom

Added `R7FixedMatrixJacobianCompensatedPrecisionTransport20260921.lean`. It
closes the exact fixed-branch precision transport square: `s -> s*r^2` changes
the compensated mass by precisely `|r|^{-q}`, while the precision-scaled mass
is invariant. The atom is registered and kernel-checked without `sorryAx`; it
is not a moving-scale or general NSR-S assertion, and R7 remains
`priority_unverified`.

### 2026-09-21 — R4 conditional branch-composition atom

Added `R4BranchAdaptedNormalizedConditionalCompositionAtom20260921.lean`.
It gives the exact two-disjoint-branch conditional composition identity for
the fixed normalized nearest-contact Gaussian, under explicit positive branch
masses. It is registered and focused kernel-checked without `sorryAx`; it does
not provide a moving-scale or NSR-S bridge, so R4 remains
`priority_unverified`.

### 2026-09-21 precision-transport/conditional-composition replay

The current tree replays at 9578 jobs, 12868 trusted declarations, and
444/928 coverage with no missing or uncovered sources. The R4/R7 atoms remain
fixed-scale conditional evidence only.

### 2026-09-21 — R7 compensated common-precision branch-fairness atom

Added `R7FixedMatrixJacobianCompensatedBranchFairness20260921.lean`. It
kernel-checks the equal-total-mass and exact `1 / 2` normalized-law identities
for two fixed invertible Jacobian-compensated Gaussian branches with common
positive precision. It is registered with no `sorryAx`; it makes no NSR-S
allocation, moving-field, posterior, or asymptotic claim, and R7 remains
`priority_unverified`.

## 2026-09-21 — R4 normalized conditional partition

Registered `R4BranchAdaptedNormalizedConditionalPartitionAtom20260921.lean`.
For a measurable positive-mass conditioning window, it proves the exact
conditional good/bad decomposition `P(s | t) + P(t \ s | t) = 1` for the
literal normalized weighted-nearest-Gaussian density. Focused Lean replay and
`#print axioms` have no `sorryAx`; evidence:
`todo/R4_NORMALIZED_CONDITIONAL_PARTITION_EVIDENCE_20260921.md`. This is
fixed-scale local bookkeeping only, so R4 remains `priority_unverified`; it
does not identify an NSR-S branch partition or a moving-scale limit.


### 2026-09-21 — R7 normalized-density rescaling atom

Added `R7FixedMatrixNormalizedDensityRescaling20260921.lean`. It kernel-checks
the post-normalization scalar-rescaling identity for a fixed compensated
Gaussian matrix. This is a narrow node-5 predecessor only: the required full
joint `(X,W)` density, its normalizer, and all phase/TV assertions remain
open.

### 2026-09-21 — R7 normal-coordinate expectation atom and Node 5 boundary

Added `R7FixedMatrixNormalCoordinateExpectation20260921.lean`.  It
kernel-checks the exact continuous-test-observable expectation law for the
fixed affine normal coordinate of a normalized Jacobian-compensated Gaussian.
It advances only the conditional normal-coordinate part of Node 5.  The full
joint `(X,W)` law is explicitly retained as blocked on absent product Gaussian,
tilted-law, phase-map, and pushforward APIs; see
`R7_FIXED_MATRIX_NORMAL_COORDINATE_EXPECTATION_EVIDENCE_20260921.md`.  R7
remains `priority_unverified`.

### 2026-09-21 — R4 global relative-moment manuscript integration

The current R4 manuscript now exposes the literal scalar global
relative-moment, relative-evidence, and total-variation chain as Theorem 8,
with an explicit two-tail constant in the proof. Independent integration audit:
`R4_GLOBAL_RELATIVE_MOMENT_MANUSCRIPT_INTEGRATION_AUDIT_20260921.md`.
This is a conventional analytic result under a globally Holder prior and a
coalescing `tau -> 0` path; it is not Lean-formalized and does not change R4's
`priority_unverified` disposition.

### 2026-09-21 — G1-2 allocated local-section image bridge

Added `G1_2AllocatedLocalSectionImageRealization20260921.lean`, a kernel-checked
bridge from an explicitly certified measurable, fibre-pure allocated local
section to the G2-1 Borel-pullback/physical-base/local-area interface. The
section and window certificates remain explicit; no allocation-to-chart
transport has been inferred. Evidence:
`G1_2_ALLOCATED_LOCAL_SECTION_IMAGE_REALIZATION_EVIDENCE_20260921.md`.

## 2026-09-21 — G1-2 fixed-source actual-zero-slice section graph

Registered `G1_2FixedSourceLocalActualSection20260921.lean` with evidence
`G1_2_FIXED_SOURCE_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.  For a Borel
ambient set already certified inside one owned fixed-source tangent-ball
actual-slice image, it constructs a Borel tangent cell with the two directed
actual-zero-slice graph relations, common-coordinate-window containment, and
the existing normal-Gram Hausdorff identity.  The source-side image certificate
is retained explicitly: this does not construct the required allocated-piece
zero-fibre-to-slice-image containment.  G1-2 and G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 → G2-1 countable two-sided local-section composition

Registered `G2_1CountableLocalSectionCertificateComposition20260921.lean`,
with evidence `G2_1_COUNTABLE_LOCAL_SECTION_CERTIFICATE_COMPOSITION_EVIDENCE_20260921.md`.
For a Borel, common-normal-rank countable allocated family, supplied bounded
Borel tangent cells and the two actual-zero-slice image inclusions now yield
the exact canonical-physical-base normal-Gram Hausdorff-area sum.  The proof
derives each allocated piece's fibre purity from its forward slice inclusion
and derives the needed physical-base/image equality internally, so callers no
longer state either as a raw premise.  The image inclusions remain explicit
geometric certificates.  The stronger single-piece pullback theorem cannot
directly serve arbitrary tangent cells because its image is a window-preimage
intersection, not the caller cell; this distinction is documented in the
evidence.  No general allocation-to-slice or coarea theorem follows. G1-2
and G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 refined source/common-window cover topology

`G1_2RefinedSourceWindowCover20260921.lean` proves the local positive-radius
and countable Lindelöf-cover layers of the refined source/window route,
conditional only on an ambient-open common-window family containing each
zero-fibre centre.  It cleanly isolates the remaining API gap: the present
fixed-source Euclidean closed coordinate window is not an ambient open
neighbourhood and supplies no all-zero-fibre reconstruction.  Evidence:
`G1_2_REFINED_SOURCE_WINDOW_COVER_EVIDENCE_20260921.md`.  G1-2 and G2-1
remain `in_progress`.

## 2026-09-21 — G1-2 supplied refined-neighbourhood countable allocation

`G1_2RefinedSourceWindowCountableAllocation20260921.lean` completes the
purely global topological layer left after the earlier refined-cover atom:
under an explicit ambient-open, centre-containing `commonWindow` family, a
nonempty literal zero fibre has a natural-number-indexed Borel least-index
allocation whose cells are pairwise disjoint, cover the fibre, and lie in
their selected refined source/window parents.  The theorem deliberately does
not claim that the existing fixed-source coordinate API supplies those ambient
windows.  Evidence:
`G1_2_REFINED_SOURCE_WINDOW_COUNTABLE_ALLOCATION_EVIDENCE_20260921.md`.

## 2026-09-21 — G1-2 hard local coordinate-to-ambient bridge

Registered `G1_2CommonWindowAmbientNeighborhood20260921.lean`.  The proof
uses a minimum of two independently derived positive radii and then uses local
zero-fibre recognition plus the partial-homeomorph left inverse to reconstruct
every zero-fibre point in the resulting owned ambient ball through the actual
frozen-normal slice.  It does not claim that canonical allocation cells are
these local balls or that they form a countable cover; the global G1-2/G2-1
allocation bridge remains open.

## 2026-09-21 — G1-2 local ambient germs assembled into a countable allocation

`G1_2AmbientRefinedAllocationActualSlice20260921.lean` closes the previously
missing topological composition: owned local ambient balls are selected at
all literal zero-fibre points and fed to the refined Lindelöf/disjointification
layer.  Its output is Borel and pairwise disjoint and covers `zeroFibre`; for
each cell the zero-fibre restriction is forward-contained in the selected
centre's `actualZeroSlice` image.  The restriction is essential, since no
fibre-valued slice image can contain an arbitrary ambient cell.  Consequently
this is not a whole-piece image or area theorem.  Evidence:
`G1_2_AMBIENT_REFINED_ALLOCATION_ACTUAL_SLICE_EVIDENCE_20260921.md`.

## 2026-09-21 — G1-2 ambient zero-fibre ball local section and area

Registered `G1_2AmbientBallLocalActualSection20260921.lean` with evidence
`G1_2_AMBIENT_BALL_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.  At one owned
clean-stratum centre it chooses an ambient open ball whose literal
`ball ∩ zeroFibre` is Borel and is exactly represented by a measurable
frozen-normal actual-slice cell, with coordinate closed-ball containment and
the established normal-Gram Hausdorff area identity.  The proof separately
shrinks the ambient radius for chart source, common coordinate closed ball,
and the tangent area ball.  This is not a theorem about refined or allocated
cells: it supplies neither their reverse image inclusion nor any countable
or global area conclusion.  G1-2 and G2-1 remain `in_progress`.

## 2026-09-21 — G1-2 ambient-ball Borel-restriction certificate

Registered `G1_2AmbientBallRestrictedLocalActualSection20260921.lean` with
`G1_2_AMBIENT_BALL_RESTRICTED_LOCAL_ACTUAL_SECTION_EVIDENCE_20260921.md`.
For one owned centre, every Borel subset of its certified `ball ∩ zeroFibre`
now has a measurable frozen-normal cell with two-sided `actualZeroSlice`
image realization and the normal-Gram Hausdorff-area identity.  This is the
local restriction theorem needed by the refined ambient cells.  It does not
identify those cells with `nearLevelAllocatedRectanglePiece`; existing G2-1
assembly therefore has a genuine allocation/physical-base type mismatch and
is not invoked or upgraded.  G1-2 and G2-1 remain `in_progress`.

## 2026-09-21 — refined zero-fibre global normal-Gram assembly

The new theorem `exists_refined_actualSlice_zeroFibre_area_assembly` proves
the refined conditional route from local Borel ball restrictions through a
countable disjoint cover to one Hausdorff/normal-Gram tsum.  Its common-dimension
hypothesis is explicit; the result does not promote the unconditional G1-2 or
G2-1 gate.

## 2026-09-23 — G2-2 coordinate and charge interfaces

Added the focused set-identification and area-to-charge atoms.  Their
preconditions deliberately retain the measure-transport and literal-slice
containment obligations, so this sprint item does not change the G2-2 gate
status.

## 2026-09-23 — G2-2 fixed-anchor local charge handoff

Registered `G2_2FixedRankLocalSliceChargeComposition20260923.lean` as the
narrow composition atom linking the literal local density floor to the
canonical charge lower bound. It preserves the exact local/canonical
zero-fibre intersection, local-floor containment, nonemptiness, matching
dimension, and Hausdorff-area hypotheses. It is not an allocation geometry,
coarea, or tail completion; G2-2 remains `in_progress`.

### 2026-09-23 G2-2 Jacobian-weighted linear transport atom

`G2_2JacobianWeightedLinearTransport20260923.lean` now formalizes the valid
same-space determinant-weighted restricted COV law and the cross-type
calibrated-pushforward interface.  It rules out no new geometry and does not
claim a determinant for the ambient-to-normal×tangent map: the decisive next
proof remains the explicit equality between its calibrated pushforward volume
and the chosen product measure.  Evidence:
`G2_2_JACOBIAN_WEIGHTED_LINEAR_TRANSPORT_EVIDENCE_20260923.md`.

### 2026-09-23 — R7 per-sign fixed-normal density transport

Registered `R7BranchAwareFixedNormalModel20260923.lean`.  It kernel-checks the
finite per-sign affine-normal COV that produces the reciprocal determinant
weight and derives the two-branch normalized mass ratio.  It is deliberately
restricted to fixed normal data.  The required `(X,Y)` posterior measure,
measurable sign allocation, parameter-dependent joint COV/Fubini, explicit
`(sign, coordinate, W)` density, and TV argument are still absent; R7 remains
`priority_unverified`.  See
`R7_BRANCH_AWARE_JOINT_DENSITY_MODEL_AUDIT_20260923.md`.

### 2026-09-23 G2-2 normal–tangent rectangle calibration

Registered `G2_2NormalTangentProductHausdorffCalibration20260923.lean`.
It kernel-checks both normal-Gram and reciprocal-normal-Gram product-volume
identities on fixed-base normal×tangent rectangles, including the literal
`SourceNormal × SourceTangent` coordinate direction. Evidence and the exact
nonlinear-cell blocker are in
`G2_2_NORMAL_TANGENT_PRODUCT_HAUSDORFF_CALIBRATION_AUDIT_20260923.md`.
It does not make an arbitrary Borel canonical COV subcell rectangular or
supply its nonlinear RN/product-disintegration formula, so G2-2 remains
`in_progress`.

### 2026-09-23 G2-2 finite linear weighted product calibration

Registered `G2_2FiniteLinearSubclassWeightedProductCOV20260923.lean`. It turns the actual finite-dimensional frozen derivative equivalence into an exact globally weighted and restricted normal×tangent product-volume pushforward, with the reciprocal Haar factor derived from the map. This closes that linear calibration subtask. The nonlinear inverse/physical Gaussian density match remains an explicit next theorem; no G2-2 parent status changes.
