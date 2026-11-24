# N3 fixed-cell normal DCT blueprint (2026-09-13)

## Target

Close the local analytic atom needed before the physical posterior quotient:
on one literal stratum point and one fixed intrinsic normal closed ball, the
rescaled residual Gaussian likelihood converges in integral to the derivative
normal Gaussian. A continuous prior/test/Jacobian weight must be allowed on
the same fixed ball.

## Permitted inputs

Use only the literal residual, an F-derived certified Taylor window, and the
derived positive normal scale. The radius is fixed before `epsilon → 0`.
No atlas enumeration, posterior measure, user supplied majorant, expanding
normal domain, or global `G_q` tail may enter this atom.

## Checkable declarations

* `tendsto_integralOn_rescaledNormalLikelihood_to_linear`
* `tendsto_integralOn_rescaledNormalLikelihood_mul_continuous_to_linear`

Both must pass a focused Lake check and an axiom audit containing only
`propext`, `Classical.choice`, and `Quot.sound`.

## Boundary

This atom supplies neither a positive cell limit after inverse-chart transport
nor the common physical-cell domination required by N2. It therefore cannot
promote N3 or the global bounded-Lipschitz theorem.
