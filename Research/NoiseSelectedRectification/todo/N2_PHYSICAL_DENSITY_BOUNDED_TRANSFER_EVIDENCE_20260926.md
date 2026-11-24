# N2 bounded physical-density transfer (2026-09-26)

## Lean artifact

`N2PhysicalDensityBoundedTransfer20260926.lean` proves
`lintegral_withDensity_le_const_mul`: if a physical measure is represented as
`μ.withDensity w` and `w ≤ C` μ-a.e., every nonnegative source integrand has
physical integral at most `C` times its μ-integral.  The restricted-cell form
is provided for direct use in `Spec.cellBound` callers.

## Scope boundary

This strictly narrows the normal-to-physical gap to a concrete density
certificate when such a representation is available. It does not prove that
the current NSR Hausdorff allocation is a bounded density over the intrinsic
source measure, nor chart-image, coarea, or epsilon transport. The generic N2
physical interface therefore remains blocked.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/N2PhysicalDensityBoundedTransfer20260926.lean
```

The module uses only the accepted Mathlib infrastructure axioms.
