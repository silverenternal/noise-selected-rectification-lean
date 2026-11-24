# Actual NSR-S posterior residual contraction rate

`P2NSRSResidualContractionRate.lean` proves a quantitative moving-event bound
for the existing genuine probability posterior, using only clean NSR-S
geometry, local stratum ownership, the actual Gaussian prior compatibility,
and nonemptiness of the literal fibre. There is no nonescape, `G_q` budget,
supplied local mass coefficient, evidence floor or posterior-tail hypothesis.

## Public F-side theorem

`exists_minimumRank_actualPosterior_contraction_rate` returns:

- an attained minimum derivative rank q, with explicit attainment and
  minimality among all literal stratum points;
- C>0 and `0<epsilon0<=1`, independent of the requested exponent a;
- for every real a>0 and `0<epsilon<=epsilon0`,

```text
Pi_epsilon {x : delta(q,a,epsilon) <= norm(F(x)-target)}
  <= C * epsilon^a,
delta(q,a,epsilon) = epsilon * sqrt(2*(q+a)*log(1/epsilon));
```

- convergence to zero of this actual posterior event's real-valued mass.

`tendsto_residualThreshold_zero` separately proves that delta tends to zero
at positive small noise. This makes the theorem a shrinking residual-level
estimate, beyond the previously available fixed-gap event convergence.

## Proof and classical mechanism

The existing F-derived evidence theorem gives `Z_epsilon>=c*epsilon^q` on a
small window. The probability prior and actual residual likelihood bound
the event numerator by `exp(-delta^2/(2*epsilon^2))`. The new exact scalar
identity `threshold_exponential_div_noise_pow` evaluates the latter divided
by `epsilon^q` to `epsilon^a`. Hence `C=c^-1` works throughout the same
window for all a>0. The proof uses `residualPosteriorMeasure_toReal_apply`,
so the conclusion concerns the actual posterior measure, not an unrelated
formal ratio. Measurability of the moving event follows from continuity of
the actual residual norm.

The threshold-square limit is the classical power-times-log limit followed
by continuity of square root. Event mass convergence is squeezed between
zero and `C*epsilon^a` using positive real-power continuity.

This is a classical exponential (Chernoff-type) likelihood bound combined
with a Laplace evidence lower bound. “Chernoff-type” describes that elementary
mechanism, not a verified literature citation claiming a prior theorem with
the exact current NSR-S hypotheses. The generic ratio estimate was already
proved in `P1EnergyGapPosteriorTail.lean`, and an epsilon-sqrt-log threshold
already appears for a specific radial witness in
`P1RadialTwoScaleComplement.lean`. The new project contribution is its
complete F-derived instantiation for the general actual NSR-S posterior,
with an attained minimum rank and every positive polynomial error exponent.
No mathematical first-discovery or optimal-rate claim is made.

## Verification and limits

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSResidualContractionRate.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P2NSRSResidualContractionRate.olean
```

Exit 0 with no warnings. The final log is
`todo/G2_NSRS_RESIDUAL_CONTRACTION_RATE_CHECK_20260913.log`; the exponential
identity, threshold limit and actual-posterior theorem each print exactly
`propext`, `Classical.choice`, `Quot.sound`. No new axioms or admitted proofs
were introduced. No integration/ledger/main-TODO file was changed.

The result bounds residual norm, including for nonproper maps. Small
residual can occur far from compact sets, so it does not imply spatial
tightness or distance-to-fibre control without extra geometric assumptions.
It does not identify the limit measure, prove minimum-rank mixture weights,
or close the countable physical-tail/`G_q` bridge. The radius is explicit;
the positive constants are derived existentially from actual local geometry.
