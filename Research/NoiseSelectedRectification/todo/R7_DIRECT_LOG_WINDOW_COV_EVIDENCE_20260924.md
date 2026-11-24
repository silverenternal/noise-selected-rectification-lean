# R7 direct logarithmic window CoV evidence (2026-09-24)

`R7DirectLogWindowCOV20260924.lean` kernel-checks
`map_escapeScalar_target_Ioc_eq`.  For `A,c > 0`, it proves the literal
measure equality from the positive square-Jacobian target on
`Ioc 0 (unescapeScalar A c)` to the explicit logarithmic density on `Ioc 0 c`.
The proof uses `lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn` for the
inverse `unescapeScalar` and the checked pointwise identity
`A exp(Ay) * squareCoordinateJacobian(unescapeScalar A y)`.

It does not start from `r7TaggedSquareSignReference`.  The remaining producer
is the raw origin-touching positive/negative square pushforward equality, then
the exact sign-tag algebra.  Thus no `R7PositiveWindowTransport.local_eq`,
global escape CoV, conventional TV, or `L1` claim follows here.

Verification:

```sh
lake build Research.NoiseSelectedRectification.R7DirectLogWindowCOV20260924
lake env lean scripts/NSRTrustedBoundary.lean
bash scripts/check_nsr_trusted_boundary.sh
```

The exported theorem reports only `propext`, `Classical.choice`, and
`Quot.sound`.
