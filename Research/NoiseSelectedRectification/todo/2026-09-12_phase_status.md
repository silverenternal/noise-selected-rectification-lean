# Phase status — 2026-09-12

This is an evidence index, not a claim that every research phase is complete.

## G0

The submitted commit and manuscript package are identified, and both manuscript
builds plus both figure-generation commands passed. The root Lean project was
located and its pinned toolchain/dependencies installed. The clean Lean build and trusted-boundary check both passed; the exact outputs are recorded in `todo/G0_reproducibility_log.md`.

## G1

The direct-comparator audit is recorded at theorem level in
`P1_THEOREM_NUMBER_PRIOR_ART_MATRIX_20260806.md` and
`P2_N0_COMPARATOR_MATRIX.md`. The active extension is frozen by
`P2_INDEPENDENT_CLAIM.md` and `P2_G0_EXACT_CLASS.md`, with explicit retirement
conditions. These artifacts support the two G1 ledger rows; they do not make
the extension historically novel. `P2BareCellEnvelope.lean` now proves that
an unrestricted summable cell envelope is equivalent to finite mass on a
countable measurable partition. Strict separation for that interpretation is
`failed`; the physical-majorant comparison and G1-2 remain open. See
`todo/G1_BARE_CELL_ENVELOPE_EVIDENCE_20260912.md`.

## G2

The repository contains substantial witness-level and conditional-atlas
formalisation. The generic nonlinear coarea/disintegration, F-derived global
allocation/tail implication, and arbitrary NSR-S bounded-Lipschitz theorem
remain open. The three G2 rows therefore stay `in_progress` and are not
promoted by special examples. `todo/G2_2_GLOBAL_TAIL_OBLIGATION_AUDIT_20260912.md`
now records the exact uniform physical-cell estimate and a minimal countermodel
showing why summable intrinsic stratum masses alone do not imply that estimate.
The verified N2 Gaussian same-cell bridge is recorded in
`todo/P2_N2_ACTUAL_ALLOCATION_GAUSSIAN_BRIDGE_EVIDENCE_20260912.md`; it is a
finite-noise conversion identity and does not supply the missing uniform bound.
Additional supporting atoms are recorded in
`todo/P2_N1_FINITE_DIM_TUBE_COV_ATOM_EVIDENCE_20260912.md` (finite-dimensional
square change of variables) and
`todo/P2_G2_TERMINAL_TWO_SCALE_SCHEDULE_EVIDENCE_20260912.md` (deterministic
two-scale schedule and planar Gaussian tail). Neither supplies the missing
fixed-level Hausdorff/coarea identity or the uniform physical-cell `G_q`
majorant.
The compact inverse-chart Gaussian COV/integrability atom is recorded in
`todo/P2_G2_LOCAL_GAUSSIAN_COV_INTEGRABILITY_ATOM_EVIDENCE_20260912.md`; it
remains local and does not establish the uniform physical-cell tail bound.
The normal Gaussian integrability atom is recorded in
`todo/P2_G2_NORMAL_GAUSSIAN_INTEGRABILITY_ATOM_EVIDENCE_20260912.md`; it
controls only a fixed normal chart and does not provide the global cellwise
`G_q` majorant.
The fixed-level area-squeeze/measurability atom is recorded in
`todo/P2_N1_FIXED_LEVEL_AREA_SQUEEZE_ATOM_EVIDENCE_20260912.md`; it remains a
single-cell inequality and does not establish the generic nonlinear
area/coarea bridge. The new `P2NSRSAreaSqueezeNeighborhood.lean` closes the
missing positive-radius neighborhood and measurable-subdivision interface;
`todo/P2_N1_AREA_SQUEEZE_NEIGHBORHOOD_EVIDENCE_20260912.md` records the proof.
The remaining exact-area step needs compatible covering and integration on a
fixed domain, not a zero-tolerance limit on unrelated shrinking cells.
The prerequisite compact/Borel fixed-slice atoms are individually audited in
`todo/P2_N1_FIXED_SLICE_COMPACT_BOREL_ATOM_EVIDENCE_20260912.md`,
`todo/P2_N1_FIXED_SLICE_TANGENT_CELL_ATOM_EVIDENCE_20260912.md`, and
`todo/P2_N1_OWNED_COMPACT_TANGENT_CELL_ATOM_EVIDENCE_20260912.md`.
The conditional countable posterior branch-series assembly is audited in
`todo/P1_COUNTABLE_POSTERIOR_LAW_ATOM_EVIDENCE_20260912.md`; it still requires
the missing F-side cell limits, evidence floor, and common `G_q` domination.

## G3–G4

The detailed status is recorded in `todo/G3_G4_evidence_20260912.md`. The
fixed-refresh compact-time integrability atom is independently verified in
`todo/G3_FIXED_REFRESH_TIME_INTEGRABILITY_EVIDENCE_20260912.md`; it supplies
only a supporting estimate. G3-1
and G3-2 are blocked by the unresolved G2 static posterior theorem and by
missing uniform-in-time weak derivative/source estimates. A finite endpoint
atom is now recorded in `todo/G4_POSITIVE_SCALE_ENDPOINT_ATOM_EVIDENCE_20260912.md`:
positive commuting Gaussian scales are uniquely determined by their squared
variances. G4-1 is still blocked by
that G3 dependency and independently by the missing zero-refresh graph limit,
global Sobolev/divergence/compression estimates, and a named operator domain.
`OUPosteriorBoundaryLayer.lean`, `ConditionalVelocityIdentification.lean`,
and `RadialTwistGeneratorSelectionBoundary.lean` remain supporting
calibrations/obstructions only; no formal differentiation calculation or
planar example is promoted to either gate.
The local first-order OU contraction identity is recorded in
`todo/G4_OU_CONTRACTION_FIRST_ORDER_EVIDENCE_20260912.md`; it remains a
deterministic component calculation and does not close the posterior operator,
domain, closure, or global flow estimates.
The fixed-refresh time-integrability atom is separately documented in
`todo/G3_FIXED_REFRESH_TIME_INTEGRABILITY_EVIDENCE_20260912.md`; it remains a
supporting estimate and does not construct the required general posterior
curve or weak PDE.
Fixed-parameter posterior-velocity continuity is now separately recorded in
`todo/G3_POSTERIOR_VELOCITY_PARAMETER_CONTINUITY_EVIDENCE_20260912.md`; it does
not provide the global time curve, uniform small-noise limit, or weak PDE.
The fixed-refresh local Lipschitz/a.e.-differentiability atom is recorded in
`todo/G3_FIXED_REFRESH_LOCAL_LIPSCHITZ_ATOM_AUDIT_20260912.md`; it likewise
does not provide global Gaussian Sobolev/source estimates or the limiting PDE.
`todo/G3_FIXED_REFRESH_DIVERGENCE_TAIL_ATOM_EVIDENCE_20260912.md` additionally
records local coordinate-divergence measurability and integrability; it does
not identify the global weak source/divergence.

## Workflow and parallel proof atoms

`todo/TAO_WORKFLOW_ALIGNMENT_20260912.md` records the checked Tao Lean proof
 tour and Blueprint/PFR workflow: write a human blueprint first, atomise
 obligations, parallelise independent holes, distinguish dependency states, and
 require kernel/trusted-boundary checks before promotion. In accordance with
 that protocol, `P2_G2_LOCAL_NORMAL_GRAM_CERTIFICATE_BLUEPRINT.md` and
 `P2G2LocalNormalGramCertificate.lean` add two small G2 atoms. Their direct
 target checks exit 0 with only `propext`, `Classical.choice`, and
 `Quot.sound`; the N1 compact, tangent, and owned tangent-cell atoms are
 checked under the same trusted boundary. These local checks do not close the
 nonlinear area/coarea bridge.

The build strategy audit is recorded in `todo/G0_build_strategy_20260912.md`:
the new neighborhood and bare-envelope modules, together with the four
previously added local files, are now explicit default-library roots and
trusted-boundary imports. The completed integration checks are recorded in
`todo/G0_reproducibility_log.md`.

The finer Phase-II index in `todo.json` was audited separately: N0 and N4/N5
are completed, N1/N2 are in progress, and N3/N6 are pending with their
remaining obligations preserved. The direct N3 interface checks and the N6
hard-gate review are recorded in `todo/N3_N6_GATE_AUDIT_20260912.md`; they add
conditional assembly evidence without promoting either phase. These statuses
are not replaced by the coarser G0–G5 ledger.

The cross-file status and evidence-path audit is recorded in
`todo/GLOBAL_LEDGER_AUDIT_20260912.md`; it found no stale promotion or broken
evidence reference.

G2 conditional majorant extension: finite restrictions and uniform normalized
tails now pass focused checking and an explicit 9819-declaration trusted audit.
The likelihood/noise-window and ENNReal finite-total semantics have been
corrected. See `P2_G2_PHYSICAL_MAJORANT_RESTRICTION_EVIDENCE_20260912.md`.
This does not instantiate the F-side geometric envelope or change parent gates.
