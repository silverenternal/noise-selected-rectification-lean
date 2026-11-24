# R7 critical-root reciprocal scale evidence (2026-09-19)

## Claim checked

`VPSP.R7CriticalRootReciprocalScale20260919.tendsto_nat_div_critical_root`
proves, for any selected family `T : ℕ → ℝ` satisfying

```text
∀ n, 0 ≤ T n
∀ n, scalarLogTailPhase 1 (n : ℝ) (1 / 2) (T n) = 0,
```

that

```text
Tendsto (fun n => (n : ℝ) / T n) atTop (nhds (1 / 2)).
```

The proof composes the previously checked limit `T n / (2 n) → 1`
with inversion and multiplication by `1/2`; eventual positivity follows from
the literal root lower bound `2 n ≤ T n`.

## Scope and non-claims

This is a fixed scalar equation-(49) natural-cutoff result for selected
nonnegative roots. It does not construct roots, establish uniqueness, or
identify a general NSR-S phase, posterior law, normalizer prefactor, or TV
limit. It therefore supplies a reusable reciprocal scaling atom while leaving
the R7 parent gate `priority_unverified`.

## Verification

- Focused: `lake build Research.NoiseSelectedRectification.R7CriticalRootReciprocalScale20260919`
- Trusted replay imports the module in `scripts/NSRTrustedBoundary.lean`.
- The declaration prints only foundational axioms (`propext`, choice,
  quotient soundness), with no `sorryAx`.
