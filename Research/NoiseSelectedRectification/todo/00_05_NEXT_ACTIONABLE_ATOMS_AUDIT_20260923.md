# 00→05 next actionable atom audit (2026-09-23)

Status: **superseded as the active queue on 2026-09-23.** Historical
dependency evidence below remains valid at its recorded scope. The current
admission queue, task IDs, parallelism, and stopping rules are in
`00_05_EXECUTABLE_CONVERGENCE_BACKLOG_20260923.md`; neither document certifies
an NSR-S instantiation, originality, priority, Q2 status, or submission
readiness.

## Evidence read

This audit used:

- `00_05_REPLAY_AUDIT_20260921.md` and the tail of
  `05_execution_ledger.md` for the last registered 00→05 state;
- `G2_2_REFINED_COV_MASS_TRANSPORT_BLOCKER_AUDIT_20260921.md`,
  `G2_2_ENNREAL_PULLBACK_AUDIT_20260921.md`, and
  `G2_2_CYLINDRICAL_REFINED_ALLOCATION_AUDIT_20260921.md` for the live
  G2-2 boundary;
- `G1_2_G2_1_SECTION_IMAGE_BASE_DEPENDENCY_AUDIT_20260921.md` and the
  rank-stratified area records for G1-2/G2-1; and
- the controlling task-admission files
  `10_q2_high_originality_one_week_requirement_20260914.md` and
  `15_one_week_q2_submission_delivery_standard_20260915.md`.

The repository also currently contains unregistered focused atoms
`G2_2CanonicalEuclideanCoordinateIdentification20260921.lean`,
`G2_2EuclideanCanonicalCoordinateTransition20260921.lean`,
`G2_2EuclideanCoordinateProductPullback20260921.lean`, and
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921.lean`.  Their presence
does not change a gate until the normal registration, proof-term audit,
evidence, ledger entry, and global replay are complete.

## Gate state and admissibility

| Gate group | Evidenced disposition | Consequence for new work |
| --- | --- | --- |
| G0-1, G0-2, G1-1 | passed | Maintenance only. |
| G1-2, G2-1, G2-2, G2-3 | in_progress | Admit only an atom that removes a named geometric or tail interface. |
| G3-1, G3-2, G4-1 | blocked | Do not create generic downstream wrappers; a task needs a concrete new upstream estimate or a scoped counterexample. |
| R7, R4 | priority_unverified | For the paper route, proof closure and theorem-page non-subsumption remain earlier gates than new programme expansion. |

The delivery dates in the 2026-09-14/15 documents have elapsed.  They do not
turn an incomplete package into a completed one and no later file was found
that changes the achieved-label conditions.  The admission rule remains useful
as an ordering rule: a new task needs a direct R7/R4 manuscript predecessor,
or must remove an earliest 00→05 gate which is itself necessary to the
selected theorem.

## Recommended queue

### A1 — register and audit the two already-produced bridge atoms

**Predecessor.** The last registered G2-1/G2-2 chain and the two files named
above.

**Exact task.** Independently compile and inspect
`G2_2CanonicalEuclideanCoordinateIdentification20260921.lean` and
`P2NSRSCanonicalSliceChargeAreaLowerBound20260921.lean`; if their public
statements match their documented scopes, register them, add scoped evidence,
update the ledger/reconciliation, and perform the complete trusted-boundary
replay.

**What this supplies.** The first is a set-level identification of a
canonical coordinate subcell with its Euclidean representative.  The second
is the precise implication
`c * actualSliceArea ≤ sliceCharge` under literal canonical-slice
containment, matching dimension, and a pointwise density lower bound. The density-floor
sub-obligation is now supplied locally at each literal-stratum anchor by the
registered `G2_2LocalIntrinsicGqDensityFloor20260923.lean`, but only on a
fixed-normal-rank relative neighbourhood; allocation-to-that-neighbourhood
containment remains separate.

**Finite failure test.** Reject registration or narrow the documentation if a
theorem hides an unproved measure transport, derives allocated-slice
containment from ownership alone, or has an axiom closure outside the standard
Lean closure.  Passing A1 still does not establish a product-measure
transport or the hypotheses of the area-to-charge inequality.

**Why now.** It converts two previously verbal gaps into checked interfaces
and makes the next hard theorem statement unambiguous.

### A2 — correct restricted pushforward/Jacobian theorem for the Euclidean-to-product map

**Predecessor.** A1, `G2_2EuclideanCanonicalCoordinateTransition20260921.lean`,
and `G2_2EuclideanCoordinateProductPullback20260921.lean`.

**Exact task.** State the actual coordinate map
`w ↦ WithLp.ofLp (e w)` and prove one of the following, with all
normalizations explicit:

1. a restricted pushforward identity from the Euclidean coordinate measure to
   the normal×tangent product measure; or
2. its correct Radon–Nikodym/Jacobian-density form, then specialize it to the
   Gaussian integrand consumed by the same-cell normal-tube theorem.

The theorem must use the concrete derivative equivalence and the exact
restricted coordinate cell, rather than accept the desired pushforward
identity as a hypothesis.

**Finite falsification tests.**

- Replace the derivative equivalence by scalar multiplication
  `w ↦ c w`.  The formula must acquire the corresponding determinant
  factor; an unweighted volume-preservation claim is false for `c ≠ 1`.
- Check a non-product Borel subcell.  The result must not infer
  `volume.restrict cell = normalMeasure.prod tangentMeasure` merely from
  set equality.
- If Mathlib lacks the needed finite-dimensional linear change-of-variables
  theorem, record the exact missing lemma and retain only the explicit
  restricted-pushforward interface; do not add an axiom.

**Exit artifact.** A kernel-checked theorem or a short failed/blocked audit
identifying the first non-derivable premise.  This is the shortest remaining
G2-2 bridge with potential to turn actual COV into the product-coordinate
mass used by the local tube estimate.  It is technical infrastructure, not an
independent publication-originality claim.

### A3 — zero-fibre-anchored allocation-to-canonical-slice containment

**Predecessor.** A1 and the proved rank-stratified Borel actual-slice area
assembly.

**Exact task.** Test a strengthened, explicitly named allocation construction
whose pieces are defined on the zero fibre before ambient normal thickening.
Prove that each resulting Borel actual-slice image is contained in the
matching literal
`nearLevelCanonicalAllocatedStratumSlice`; combine it with a stated
lower-bound lemma for the live `G_q` density to invoke the A1 area-to-charge
bound.

**Finite falsification tests.**

- Re-run the positive-volume/empty-own-zero-slice countermodels recorded in
  the G1-2 audits.  The proposed construction must exclude them by an actual
  hypothesis or definition, not by an implication from current NSR-S
  ownership.
- Use a variable-normal-rank example.  The theorem must remain per-rank and
  must not introduce a false global Hausdorff dimension.
- If a positive density lower bound fails near a fibre point, record this
  as the stopping boundary rather than treating it as derived from
  nonescape.

**Exit artifact.** Either a Lean theorem for the strengthened class plus a
separate applicability audit, or a countermodel-driven retirement.  This is
the only honest route by which existing refined area results can charge the
literal canonical budget.

### A4 — derive the remaining local normal-tube certificates for one concrete class

**Predecessor.** A2 and A3.

**Exact task.** Choose one exact finite-dimensional family that genuinely
satisfies the strengthened allocation construction, and derive rather than
postulate: positive-normal cylinder, product envelope, base-footprint to
slice-charge inequality, and uniform moving-evidence floor.  Compose them
with the already registered actual-tail and BL atoms.

**Finite falsification tests.** A zero-fibre-only subcell may give only a
zero-normal cylinder; it cannot establish positive-normal saturation.
Changing the normal coefficient to a decaying or non-uniform field must
either preserve the stated envelope constants or lie outside the theorem.

**Exit artifact.** A scoped posterior-tail/BL theorem for that concrete
class, or a failed certificate audit.  This could become a real mathematical
result only if the class is broader than a restatement of a standard
finite-dimensional Laplace calculation and its comparison boundary is
completed.

### B1 — R7 main-proof closure, ahead of any new R7 extension

**Predecessor.** `R7_Q2_GAP_CLOSURE_REPORT_20260916.md` and the current
on-disk atoms `R7LogTailSectionBridgeAtom.lean`,
`R7MinSetGeometryAtom.lean`, and `R7LogLogNormalizerAtom.lean`.

**Exact task.** Reconcile the older gap report with the current files:
focused-compile the critical comparison and the three formerly missing glue
atoms; verify whether their declarations are registered and transitively used
by the active R7 proof chain; then produce a single end-to-end theorem
composition for the displayed R7 main result or record the first failed
composition edge.

**Focused replay recorded on 2026-09-23.**
`lake env lean Research/NoiseSelectedRectification/R7LogTailCriticalIntegralComparison.lean`
passes and prints only `propext`, `Classical.choice`, and `Quot.sound` for
its five printed declarations.  The old line-105 concern is therefore not a
current focused-compilation failure.  The remaining test is compositional:
an isolated compiling glue theorem is not a main-proof closure if no theorem
composes it with the normalizer and TV statement.

**Exit artifact.** One audited composition theorem and manuscript-location
map, or a precise blocked record.  This is a stronger use of effort than
creating another fixed-matrix variation, because it addresses the earliest
unresolved R7 proof gate.

### B2 — R7/R4 theorem-level non-subsumption closure after B1

**Predecessor.** A fully composable scoped theorem statement from B1, or the
already complete R4 statement.

**Exact task.** For the closest already recovered primary comparators, make a
hypothesis-by-conclusion table tied to the final displayed theorem, including
the noncompact escape coordinate, normalization regime, and TV conclusion.
For the Piterbarg--Fatalov boundary this includes the cited Ellis--Rosen
route; for inaccessible material, give a bounded `source_limited` result
with retrieval evidence and a retirement/narrowing condition.

**Finite failure test.** If any recovered theorem subsumes the displayed
claim, retire it as a priority lead and narrow the manuscript statement.
Do not use a search gap as non-subsumption evidence.

**Exit artifact.** A readable theorem/page audit, not a priority assertion.
Only after this, independent proof audit, clean manuscript build, and dated
journal-category evidence can `priority_unverified` be reconsidered.

## Explicitly deferred items

- General G3/G4 work remains blocked because no task above supplies the
  missing uniform source majorant, almost-everywhere source limit, evidence
  limit, graph convergence, or dissipation identity.
- More fixed-scale/fixed-matrix R4/R7 calibration atoms are deferred until
  B1 identifies a concrete missing proof edge.  They would not remove the
  earliest manuscript gate.
- Broad literature search is deferred.  B2 is a finite theorem-page check
  after the final statement is fixed, not an open-ended search programme.

## Recommended execution order

1. A1 can run immediately and in parallel with B1's focused compilation.
2. A2 is the next hard G2-2 theorem target once A1 is registered.
3. A3 is independent of the linear-Jacobian proof only up to its containment
   and density-lower-bound parts; its countermodel test can run in parallel.
4. A4 waits for the exact outputs of A2 and A3.
5. B2 waits for a stable theorem statement from B1.

Every completion should follow the project workflow: finite blueprint,
atomic kernel proof or falsification, independent adversarial audit, evidence
file, ledger/reconciliation update, and a global replay.  A passing child
does not promote a parent gate.

