# G2-2 abstract tail-transfer audit

Date: 2026-09-12

## Verified reusable atom

`P1SingleIntegralEnergyAtlasBridge.lean` already proves the exact **conditional**
tail transfer pattern in
`SingleIntegralEnergyAtlasCertificate.tail_le_allocatedGeometricMassTail_of_local_coarea_bound`.
For a nonnegative contribution `c(parameter,i)`, a nonnegative constant `C`,
and the explicit hypothesis

```text
∀ parameter i, c(parameter,i) ≤ C * allocatedGeometricMass i,
```

it proves, for every head `N`,

```text
∑' i, c(parameter, i + N)
  ≤ C * ∑' i, allocatedGeometricMass (i + N).
```

The neighboring `uniformTail_of_local_coarea_bound` then gives an eventually
small tail.  This is a kernel-checked finite/countable summation atom and
uses only the project's standard trusted boundary.

## Why it does not close G2-2

The theorem's `allocatedGeometricMass` is already an atlas envelope attached
to a `SingleIntegralEnergyAtlasCertificate`.  It cannot be instantiated with
the NSR-S literal masses `M_alpha` without first proving the missing uniform
physical-cell estimate

```text
∫_{E_{alpha,j}(ε)} L_ε dμ ≤ C * profileScale(ε) * M_alpha.
```

In particular, the existing theorem does not provide the nonlinear
Hausdorff/area/coarea identity, normal-Jacobian comparison, or the
`alpha,j,epsilon`-uniform distortion bound.  Reusing it as if those hypotheses
were available would hide the exact G2 blocker.  Therefore this audit records
a reusable conditional atom while keeping G2-2 `in_progress`.

## Verification

The declaration and its axiom report were checked with:

```text
lake env lean Research/NoiseSelectedRectification/P1SingleIntegralEnergyAtlasBridge.lean
```

The existing file terminates successfully and reports only the repository's
trusted axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx` is
used by the tail-transfer declaration.
