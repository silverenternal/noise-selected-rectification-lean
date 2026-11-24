# N6 final theorem and source gate audit (2026-09-25, second-stage scope)

This is a current-state audit of the N6 hard gate in `todo.json`.  It is an
evidence record and does not promote N6.  QTDS, the former JMAA manuscript,
R4, and R7 are outside the active second-stage N1/N2/N3 line.

## Status inputs

The current `todo.json` status vector is:

| task | status | consequence for N6 |
| --- | --- | --- |
| N1 | `in_progress` | finite-noise pure-dimensional route is closed under explicit contracts; the generic small-noise physical transport is not closed |
| N2 | `in_progress` | conditional COV/image and finite/countable budget consumers exist; generic off-fibre transport and one common physical `G_q` budget are not closed |
| N3 | `in_progress` | evidence-floor and complement-observable suppression are closed; fixed-cell limits and global posterior/BL assembly are not closed |
| N4 | `completed` | this independent witness does not supply the missing N3/N1/N2 generic bridges |
| N6 | `pending` | no final theorem or submission gate may be promoted |

The N6 dependency list is `N3`, `N4`; therefore N3's current
`in_progress` status alone prevents N6 completion.

## Acceptance-criterion audit

| N6 criterion | Current evidence | Decision |
| --- | --- | --- |
| no `sorry`, user axiom, opaque analytic bridge, or uninstantiated external theorem on the final Lean boundary | The registered trusted-boundary replay checks the current imported declarations and allows only `propext`, `Classical.choice`, and `Quot.sound`.  This proves proof-term hygiene for registered modules.  There is no final theorem boundary yet, and the generic N3/N2 callers remain uninstantiated. | **not achieved** |
| paper proof and Lean dependency graph have matching theorem nodes and explicit citations | Supporting atoms have evidence files and ledger entries, but no rank-stratified final theorem node or matching paper proof has been assembled. | **not achieved** |
| novelty wording is restricted to the exact verified theorem and historical-first language is absent | Local evidence records preserve scoped claims, but the final theorem/source comparison is explicitly deferred until N3/N2 close. | **not achieved** |

## Closed supporting atoms found by this audit

The stale citation-only fixed-slice area item is now a checked supporting atom:
`N1GeneralFixedSliceAreaKernelAudit20260925.lean` packages the literal
compact Borel area identity and its trusted-boundary proof.  This closes that
local producer obligation only.  It does not discharge N3, generic physical
`Spec`, common `G_q` domination, countable physical reassembly, or N6.

The following current modules remain explicitly conditional and therefore are
not N6 promotions:

* `N1GenericActualInverseGqDominationBoundary20260925.lean` (same-cell
  distortion is a caller premise);
* `N1GenericActualZeroSliceGqCharge20260925.lean` (zero-slice charge only);
* `N2CountableGqBudget20260925.lean` (global label injectivity premise);
* `N2MultiplicityWeightedGqBudget20260925.lean` (explicit fibre-weight
  premise);
* `P2N3FixedCellNormalizedRemainderBridge20260925.lean` (physical remainder
  decomposition and estimates are caller premises).

## Remaining hard obligations

N6 stays pending until all of the following have theorem-level producers and
an integrated proof:

1. finite-noise off-fibre likelihood transport to the zero-slice charge;
2. a common physical `G_q`/cell-integral majorant and its countable assembly;
3. physical allocation-image or an equivalent source/image remainder bridge;
4. fixed-cell small-noise limits and global posterior/BL composition;
5. a rank-stratified final theorem, matching manuscript proof, and exact
   comparator/source audit.

No current result justifies marking any of these `completed`, `blocked`, or
`retired` globally: each has meaningful producer work remaining.  The scoped
obstructions are recorded in the N1/N2/N3 evidence files and remain active.

## Reproduction checks

The following structural checks were run from the repository root:

```text
python3 -m json.tool Research/NoiseSelectedRectification/todo.json
git diff --check
```

Both passed.  The trusted-boundary script is the authoritative proof-term
check; its green result does not establish semantic instantiation of the N6
callers.

The fixed-slice supporting atom was also replayed directly:

```text
lake env lean Research/NoiseSelectedRectification/N1GeneralFixedSliceAreaKernelAudit20260925.lean
```

It exited `0`; the exported declaration reports only
`propext`, `Classical.choice`, and `Quot.sound`.

## 2026-09-26 update — N2 scaled COV consumer

`N2OwnerBudgetCOVCellBound20260926.image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget`
now closes the scalar composition from normalized image-side COV and source
`G_q` domination to a scaled owner-mass cell bound.  This removes a duplicate
analytic caller obligation from the N2→N6 dependency chain, but its normalized
COV, source-to-physical transport, and domination hypotheses remain explicit.
Consequently N6 remains `pending`: no final theorem node, generic allocation
image bridge, or global N3 posterior/BL assembly has been produced.

## 2026-09-26 update — N3 whole-region remainder closure

`N3PromotedRegionRemainderClosure20260926` now supplies a global whole-region
rescaled likelihood and bounded-test remainder limit.  This strengthens the
whole promoted-region complement route, but it does not provide the fixed-cell
image/gap bridge, positive evidence floor, or final posterior/BL assembly.
N6 therefore remains `pending`.

## 2026-09-26 update — N3 interval adapter and authoritative replay

`N3FiniteHeadRatioInterval20260926` now combines the registered finite-head
lower and upper ratio adapters into an eventual closed interval. This removes
an analytic duplication at the N3 consumer boundary, but its finite-head
reassembly, positivity, support, and physical image/transport hypotheses remain
caller premises. The authoritative replay completed 10,241 jobs, checked
18,473 trusted-boundary declarations, and reported 686 cited / 1,591
import-closure sources with zero missing or uncovered. N6 remains `pending`:
none of the generic physical transport, common physical majorant, fixed-cell
limit, or final BL composition gates has been instantiated.

## 2026-09-26 update — N1 weighted finite-head producer

`N1PureDimensionalWeightedFiniteHead20260926` closes a reusable weighted
finite-head ENNReal envelope under `C * eta < delta`, uniformly in positive
noise. It does not supply physical image/Hausdorff transport, fixed-cell limits,
common physical `G_q`, or posterior assembly, so it does not promote N6.

## 2026-09-26 update — density transfer and cell-gap obstruction

The bounded-density transfer narrows one N2 interface to an explicit physical
`withDensity` certificate. The repaired finite countermodel confirms that a
whole-region complement estimate cannot be reused as a fixed-cell gap estimate.
Neither result closes generic transport or N6 composition.

## 2026-09-26 update — composed density/majorant consumer

The new consumer transfers a source majorant through an explicitly bounded
physical `withDensity`. It narrows a caller interface but does not instantiate
physical NSR density, chart transport, or the final posterior composition;
N6 remains pending.

## 2026-09-26 update — physical density-tail consumer

A finite source majorant now yields a uniform physical `withDensity` finite
head under explicit common-density bounds. This narrows the tail interface but
does not prove the actual NSR density or chart/coarea transport, so N6 remains
pending.

## 2026-09-26 update — parameter-dependent density tail

The finite-head physical tail consumer now permits parameter-dependent bounded
densities under one uniform source majorant. It still assumes all density and
transport certificates, so the generic N2 and N6 gates remain open.

## 2026-09-26 update — observable-tail consumer

A bounded nonnegative observable can now consume the parameter-dependent
physical density tail under explicit source-majorant and density certificates.
This narrows the N3 tail interface but does not establish actual NSR transport
or final BL assembly; N6 remains pending.
