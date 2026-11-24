# G1-2 / G2-1 / G2-2 blocker and next-atom audit

Date: 2026-09-15

Status: **audit only.** This note records the present proof boundary.  It
adds no theorem, no premise wrapper, no execution-ledger entry, and no
parent-gate promotion.

## Replayed evidence

The following checked modules were replayed from the Lake root on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceExactAssembly.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceActualZeroSliceObstruction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceTailTransfer.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceZeroFibreRestriction.lean
```

All exited zero.  The printed declarations use only the repository's usual
trusted boundary: `propext`, `Classical.choice`, and `Quot.sound`.

## What is retired, and what remains live

| Gate | Checked negative or completed subroute | Correct live obligation |
| --- | --- | --- |
| G1-2 | `P2BareCellEnvelope.lean` makes finite intrinsic mass equivalent to existence of an *unrestricted* summable measurable envelope.  Thus strict separation by a bare envelope is failed.  `P2GaussianPhysicalEnvelopeObstruction.lean` retires a fixed physical pointwise-envelope route.  The least-index empty-own-slice model also rejects derivation of an own-slice bound from Borel allocation facts alone. | Derive a geometry-linked, measurable physical redistribution with normal-section control and one-time literal `G_q` charge accounting.  Neither the failed bare predicate nor an arbitrary chosen majorant is that object. |
| G2-1 | `P2NSRSAllocatedPieceActualZeroSliceObstruction.lean` proves that an allocated ambient piece containing nonzero normal points cannot in general equal an actual zero-slice image.  This retires the ambient-piece-equals-slice-image route.  In contrast, `P2NSRSAllocatedPieceZeroFibreRestriction.lean` proves the exact identity `canonicalOwnedPhysicalBase(piece) = piece ∩ zeroFibre`; it is a valid restriction, not a coarea theorem. | Derive chart realization and Hausdorff/normal-Gram area transport for the **zero-fibre restrictions** of the selected allocation, with variable chart/rank handling where required.  The existing countable variable-chart assembly is conditional on those image equalities. |
| G2-2 | `P2NSRSCanonicalSliceExactAssembly.lean` closes literal slice-charge accounting, and `P2NSRSCanonicalSliceTailTransfer.lean` closes tail bookkeeping conditional on a same-cell local charge inequality.  The empty-section and one-stratum/countably-many-cells countermodels rule out inferring that inequality from summable intrinsic mass, Borelness, or disjointness alone. | Prove a uniform physical mass-to-single-use-slice-charge estimate after a derived redistribution/section-control theorem; then feed that proved estimate to the existing tail-transfer theorem. |

Accordingly, all three parent gates remain `in_progress`.  The countermodels
retire only the displayed inference routes.  They do not prove that a
geometry-derived normal-saturated refinement, a relative coarea theorem, or
the eventual physical-tail estimate is impossible.

## Precise next formal atom

The next admissible atom is a **fixed-source zero-fibre restriction chart
realization**, deliberately excluding all nonzero normal points:

```text
For one canonical COV source U based at x and one Borel set
B ⊆ U ∩ zeroFibre, construct a Borel tangent set T_B inside the already
obtained actual-slice radius such that

  B = actualZeroSlice(data, hclean, x) '' T_B,

and transport H^n(B) to the existing normal-Gram integral on T_B.
```

Its intended Lean endpoint is a local theorem with hypotheses that `B` lies
in the source's literal stratum and in its derived inverse-chart target; its
conclusion must include the image equality, `MeasurableSet T_B`, and the
existing weighted/Bochner Hausdorff identity.  It must not mention an ambient
allocated normal thickening or claim a physical likelihood bound.

This is feasible with the current local chart stack: the required
fixed-slice area theorem is already available in
`P2NSRSActualZeroSlicePhysicalBaseArea.lean`, and the correct physical-base
identity is already available in
`P2NSRSAllocatedPieceZeroFibreRestriction.lean`.  The new work is the
restricted chart-image realization itself.  It is narrower than the invalid
ambient-piece route and is a genuine prerequisite for the existing
`P2NSRSCountableVariableActualZeroSliceAreaAssembly` composition theorem.

A valid proof must first establish that the selected `B` is contained in the
actual inverse chart's zero-normal image neighbourhood.  If the current
canonical-source API cannot yield that containment, the atom is blocked at
that named geometric lemma; it may not be replaced by assuming the desired
image equality.

## Non-claims

This audit proves no nonlinear coarea formula, no derived normal-saturated
allocation, no physical mass-to-`G_q` comparison, no global posterior tail,
and no G1-2/G2-1/G2-2 parent result.
