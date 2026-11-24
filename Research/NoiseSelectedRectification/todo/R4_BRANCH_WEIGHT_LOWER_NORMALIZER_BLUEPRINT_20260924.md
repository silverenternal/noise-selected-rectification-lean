# R4 branch-weight lower-normalizer middleware — blueprint

## Lean-facing statements

For positive natural contact orders `m,n`, literal kernel
`h m n L`, normalizer `H m n L`, a real branch weight `q : R -> R`, and a
constant `c >= 0`, prove

```
(forall y, c <= q y) -> Integrable (fun y => q y * h m n L y) volume ->
c * H m n L <= integral (fun y => q y * h m n L y).
```

If `c > 0`, derive strict positivity of the weighted normalizer.  A selector
specialization takes `q y = rho (delta * nearestContact L y)` and derives its
pointwise floor from the two physical contact floors `c <= rho 0` and
`c <= rho tau`, with the exact identification `tau = delta * L`.

## Predecessors

* `R4BranchAdaptedAlgebraicKernelIntegrability20260924.integrable_h`;
* `R4AllSeparationUniformRatio20260924.H_pos_allSeparation`;
* `R4BranchAdaptedCanonicalGeometryAtom.scaled_nearestContact_eq_zero_or_tau`.

## Atomic proof skeleton

1. Multiply `c <= q y` by the nonnegative literal kernel.
2. Integrate this pointwise inequality, explicitly requiring integrability of
   both sides.
3. Rewrite the constant-weight integral as `c * H`.
4. Combine the lower bound with `c > 0` and `H > 0` for strict positivity.
5. For the selected specialization, split the selector value into exactly
   `0` or `tau`; do not identify it with an arbitrary branch or a density.
6. Independently, turn a global scalar Hölder error into the contact floor
   `rho(tau) >= rho(0)/2`; the explicit radius algebra requires
   `A>0`, `alpha>0`, and `rho(0)>0`.
7. Compose that scalar floor with the selector lower-bound atom only while
   retaining the explicit selected-weighted-kernel integrability premise.

## Falsification / retirement gate

The module must remain conditional on `Integrable (q*h)`.  A pointwise lower
floor alone cannot establish the real-valued Lebesgue integral.  Retire any
attempt that silently replaces the selector with `rho(delta*y)`, drops the
identity `tau = delta*L`, uses a signed `c`, or presents this as display (14),
TV, a probability law, or a Holder theorem.

## Scope

This is a lower-normalizer middleware atom only.  It neither constructs an
integrable branch weight nor proves a Holder comparison, numerator estimate,
normalised law, total-variation estimate, asymptotic, or manuscript claim.
