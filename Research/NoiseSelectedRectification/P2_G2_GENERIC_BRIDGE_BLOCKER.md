# G2 generic physical-cell bridge: audit and blocker

Date: 2026-09-12

## Verified state

The intrinsic budget layer is implemented and checkable at the algebraic
level.  In particular:

- `P2NSRSIntrinsicGqBudget.lean` defines the literal stratum mass as the
  Hausdorff integral of `closedGridDerivedIntrinsicGqIntegrand` and proves
  reindexing invariance and per-stratum finiteness.
- `P2NSRSIntrinsicGqBudgetMass.lean` proves that the one global budget gives a
  summable sequence of literal stratum masses.
- `P2NSRSIntrinsicGqBudgetTail.lean` proves a finite-head/countable-complement
  tail bound.
- `P2NSRSIntrinsicGqBudgetHead.lean` derives compact literal-stratum cores and
  one common finite canonical physical-source head.
- `P2NSRSActualAllocationGaussianBridge.lean` proves that evidence and bounded
  test numerators use the same promoted physical cells and converts both to the
  Gaussian weighted volume measure.

These facts establish bookkeeping and same-cell compatibility.  They do not
establish the nonlinear geometric estimate required by G2.

## Exact missing statement

The required estimate is at the **cell-integral** level. The alternative
fixed physical pointwise majorant for normalized Gaussian likelihoods has
been retired: `P2GaussianPhysicalEnvelopeObstruction.lean` proves it fails
on a cell containing a neighbourhood of an ordinary quadratic peak. See
`todo/G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`. Envelopes in
rescaled normal coordinates remain a viable route to the integral estimate.

No current declaration proves a bound of the form

```text
∫ x in allocatedCell epsilon n, residualGaussianLikelihood data epsilon x ∂mu
  ≤ C * (closedGridIntrinsicGqStratumMass ... owner(n)) * profileScale epsilon
```

or its bounded-test analogue, uniformly in the physical cells and with the
same `closedGridDerivedIntrinsicGqIntegrand` that appears in the global
budget.  The missing proof must supply the nonlinear fixed-slice
area/coarea/change-of-variables theorem, including the normal-Jacobian factor,
and then sum the resulting literal cell bounds.  A bound carrying the same
owner mass `M_α` for every countably many subcells `j` is not enough: summing
over `j` would overcount `M_α` (and can diverge).  The bridge must therefore
provide one of the following explicit interfaces:

```text
∀ α j ε, 0 < ε → ε ≤ ε₀ →
  integral (E_{α,j}(ε)) ≤ C * profileScale ε * m_{α,j},
∀ α, ∑' j, m_{α,j} ≤ M_α,
```

or, after grouping all subcells belonging to one owner,

```text
∀ α ε, 0 < ε → ε ≤ ε₀ →
  integral (⋃ j, E_{α,j}(ε)) ≤ C * profileScale ε * M_α.
```

The grouped cells must remain measurable and disjoint across owners.  The
existing
`P2NSRSCanonicalCellDistortion.lean` and
`P2NSRSEuclideanInverseDifferential.lean` explicitly stop before this
Hausdorff/coarea identity; their determinant identities are therefore
insufficient evidence for the estimate.

The periodic/profile modules provide a fully instantiated calibration, but
they use special parametrisations and cannot discharge this arbitrary
`NSRSFibreSkeleton` statement.  Promoting G2 on that evidence would therefore
mislabel a research question as proved.

An abstract conditional tail-transfer atom is already kernel-checked in
`P1SingleIntegralEnergyAtlasBridge.lean`: its
`tail_le_allocatedGeometricMassTail_of_local_coarea_bound` theorem sums a
uniform cellwise bound over a countable tail.  The audit
`todo/G2_2_ABSTRACT_TAIL_TRANSFER_AUDIT_20260912.md` records this reusable
piece and the exact type mismatch.  Its `allocatedGeometricMass` is an atlas
envelope supplied as an input, so it cannot be instantiated by the literal
NSR-S stratum masses until the missing nonlinear cell-to-`G_q` estimate is
proved.

## Status

G2-2 remains `in_progress` (generic bridge open), with this file as the
precise blocker evidence.  The quantified tail obligation and a minimal
countermodel showing why summable stratum masses alone do not imply it are
recorded in `todo/G2_2_GLOBAL_TAIL_OBLIGATION_AUDIT_20260912.md`.  No theorem
or assumption was added to hide the missing estimate.

## Verified refinement on 2026-09-13

`P2NSRSCanonicalSourceRankBound.lean` now proves K_n epsilon^rank upper
likelihood bounds on each complete reciprocal-grid canonical source and its
unchanged allocated cell, with K_n derived from its actual lower-Jacobian
certificate and compact Gaussian integration. Finite head reassembly and
higher-rank suppression are formalized. The displayed missing intrinsic
estimate above still has no proof: these K_n have not been charged to a
single summable family controlled by G_q.

`P2NSRSCanonicalSliceCharge.lean` gives genuine summable actual zero-slice
charges, while `P2NSRSEmptySliceDomination.lean` proves that a positive-volume
cell with empty own zero slice cannot be dominated by that charge. Existence
of such a cell in the particular selected cover is not asserted. A valid
physical-to-intrinsic charging argument must address this necessary condition.

The general positive lower evidence order at an attained minimum fibre
rank is now derived in `P2NSRSLocalEvidenceLower.lean`; it is no longer a
missing premise of fixed finite-head normalized higher-rank suppression.
The remaining global difficulty is the one-budget countable physical tail
and exact tangent/Hausdorff coefficient, not finite-noise normalization or
the existence of a local Gaussian mass estimate.
