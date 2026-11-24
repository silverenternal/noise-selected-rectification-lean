# N3 common-cell observable BL assembly (2026-09-26)

## Implemented declaration

`P2N3CommonCellObservableBLAssembly20260926.lean` proves
`VPSP.P2N3CommonCellObservableBLAssembly20260926.boundedLipschitzConverges_of_common_cell_observable_tail`.

For every unit bounded-Lipschitz test, the caller supplies (i) a limit for
each indexed cell observable and (ii) one finite head whose full-law and
target-law remainders are both uniformly below every requested tolerance.
The theorem applies the verified `N2FiniteHeadCellAssembly20260925`
finite-head squeeze and returns bounded-Lipschitz convergence of the genuine
law to the named ambient limit measure.

## Scope boundary

The theorem is an N3 analytic endpoint, not a physical allocation theorem.
Cell limits, common-head tail estimates, and target-side comparison remain
explicit hypotheses. It does not derive allocation-image identification,
normal-coordinate transport, a physical `Spec`, a `G_q` majorant, or any
coarea/disintegration statement. In particular, the current promoted
allocation cannot be claimed to satisfy these premises without separate N1/N2
certificates.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/P2N3CommonCellObservableBLAssembly20260926.lean
```

Passed; the declaration has only the project-allowed proof axioms
`propext`, `Classical.choice`, and `Quot.sound`.
