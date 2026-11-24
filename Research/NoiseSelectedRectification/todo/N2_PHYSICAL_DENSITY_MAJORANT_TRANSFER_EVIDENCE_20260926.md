# N2 physical density plus source majorant transfer evidence (2026-09-26)

`N2PhysicalDensityMajorantTransfer20260926.lean` proves the restricted-cell
inequality

```text
∫⁻ g ∂((μ.restrict s).withDensity w)
  ≤ C * ∫⁻ M ∂(μ.restrict s)
```

when `w ≤ C` and `g ≤ M` almost everywhere for the restricted source
measure, with the explicit measurability and finiteness premises.  The proof
composes the previously checked bounded-density transfer with monotonicity of
the source lintegral.

This is a conditional measure-theoretic consumer.  It does not identify the
NSR physical measure with a source `withDensity`, prove a chart/Hausdorff or
coarea formula, or provide epsilon-dependent transport.  Those certificates
remain caller obligations.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalDensityMajorantTransfer20260926.lean
```

The declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.
