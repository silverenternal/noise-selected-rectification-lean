# R7 moving-head second-half decay evidence

`R7MovingHeadSecondHalfDecay20260918.lean` is a kernel-checked analytic atom
for the literal equation-(49) critical weighted deficit.  It sharpens the
prior uniform bound on the interval `Ioc (T/2) T` to

```text
∫_{T/2}^T criticalWeightedDeficit L t dt ≤ 2 / T
```

The proof uses the exact root-normalized pointwise comparison, the elementary
inequality
`scalarEquation49Weight (1/2) t ≤ 1/t`, valid for `t > 0`, and the translated
exponential mass bound.  Consequently, along natural physical cutoffs
`L = n`, any nonnegative critical-root sequence `T n` satisfies

```text
Tendsto (fun n => ∫_{T n/2}^{T n} criticalWeightedDeficit n t dt)
  atTop (𝓝 0)
```

provided the existing root-growth fact `2*n ≤ T n` applies.  This closes the
second-half boundary layer only for that explicit natural-cutoff regime; it
does not prove the full R7 moving-head deficit, whose first-half and general
cutoff hypotheses remain separate obligations.  R7 therefore remains
`priority_unverified`.

Validation:

```sh
lake env lean Research/NoiseSelectedRectification/R7MovingHeadSecondHalfDecay20260918.lean
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
```

The file contains no `sorry` and prints only the ordinary trusted Mathlib
axioms through its imported boundary.
