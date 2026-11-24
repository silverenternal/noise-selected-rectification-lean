# N3/N6 gate audit (2026-09-12)

This audit records the strongest currently checkable evidence for the finer
`todo.json` phases N3 and N6.  It does not promote either phase: N3 still
requires the F-side asymptotic estimates, and N6 depends on N3 and on a
the remaining normal-tube/global geometric integration.

## N3 interface checks

The following modules were checked directly from the repository root
`/home/hugo/codes/noise-selected-rectification-lean`:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSRescaledPosteriorKernel.lean \
  -o /tmp/P2NSRSRescaledPosteriorKernel.nonce.olean
lake env lean Research/NoiseSelectedRectification/P2NSRSActualTubeAllocation.lean \
  -o /tmp/P2NSRSActualTubeAllocation.nonce.olean
lake env lean Research/NoiseSelectedRectification/P1StratifiedActualPosteriorLaw.lean \
  -o /tmp/P1StratifiedActualPosteriorLaw.nonce.olean
```

All three commands exited `0`.  The emitted `#print axioms` output for every
named declaration in these files contains only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or user axiom is
present.  The checked declarations include:

* positivity and positive-scale agreement of the rescaled posterior kernel;
* the quotient bounded-Lipschitz convergence assembly from supplied rescaled
  limits;
* construction of the promoted physical tube allocation and its cell/cemetery
  projections;
* probability, numerator reassembly, and bounded-Lipschitz assembly for an
  already supplied partitioned allocation.

These are interface and conditional assembly results.  Their hypotheses still
include the missing local rescaled cell limits, one common intrinsic `G_q`
physical-cell majorant, and the limiting Hausdorff mixture.  Therefore they
cannot establish N3's evidence floor or minimum-codimension comparison.

An additional local N3 atom is recorded in
`N3_FIXED_CELL_NORMAL_DCT_EVIDENCE_20260913.md`: the focused check of
`P2NSRSCompactNormalDCT.lean` proves fixed intrinsic normal-ball dominated
convergence, including a continuous slice weight, with only the three allowed
foundational axioms.  Its fixed-domain boundary is explicit; it does not
provide inverse-chart transport or the global physical-cell majorant.

## N6 gate

The final gate remains unmet. The former citation-only **local area** obstacle
was resolved on 2026-09-13 by `P2FixedChartAreaFormula.lean`, including its
actual owned inverse-slice instance; see
`N1_GEOMETRIC_AREA_ASSEMBLY_EVIDENCE_20260913.md`. N6 still requires the
normal-tube/reciprocal-Gram integration, the common intrinsic G_q cell budget,
and the actual generic N3 posterior theorem. The local area proof cannot
change N6's `pending` status on its own.

## Status decision

* N3: `pending` in the finer Phase-II index; the checked declarations are
  supporting evidence only.  Coarse G2-3 remains `in_progress`.
* N6: `pending`; no promotion or retirement is justified.

This file is an evidence record, not a completion claim.
