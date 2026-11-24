# N2 shared physical-majorant budget adapter (2026-09-26)

## Scope

`N2SharedPhysicalMajorantBudget20260926.lean` closes the finite-budget
bookkeeping atom between a physical `Spec`-style single envelope and the
shared two-family tail consumer.  If

```text
∑ᵢ ∫⁻ majorant i ∂μ.restrict (cell i) ≠ ∞,
```

then the doubled envelope has finite budget, by exact ENNReal scaling.  The
second theorem composes this with the existing shared-tail theorem and returns
one finite head controlling the sum of the scalar and bounded-observable
subcell tails.  Measurability, subcell inclusion, and both a.e. domination
certificates remain explicit premises.

This is analytic bookkeeping only.  It does not prove physical image,
Hausdorff/coarea transport, epsilon-dependent domination, or NSR allocation
geometry; those remain the N2 blocked interfaces.

## Kernel evidence

```bash
lake env lean Research/NoiseSelectedRectification/N2SharedPhysicalMajorantBudget20260926.lean
```

The focused check succeeds.  The declarations report only the standard
`propext`, `Classical.choice`, and `Quot.sound` dependencies (no `sorryAx`).

The source imports `N2SharedPhysicalMajorantTail20260926`; that consumer was
also repaired to use the verified `tsum_congr`/integral-add identity and is
registered in `lakefile.lean`.
