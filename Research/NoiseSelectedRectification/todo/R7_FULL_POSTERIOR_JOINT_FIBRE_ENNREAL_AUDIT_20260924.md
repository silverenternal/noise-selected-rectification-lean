# R7 full-posterior joint-fibre `ENNReal` producer — audit

The theorem uses the actual density definition
`D = r7PhysicalNormalizerInv • r7TaggedTargetDensity` through the already
registered literal normal-marginal expansion. It handles the density scalar
action as `ENNReal` multiplication under `lintegral_const_mul`; the raw
joint-fibre theorem supplies the remaining two factors.

The premise `t > 0` is retained because the raw normal-coordinate rescaling
requires positivity of the literal square coefficient. The sign `s` remains
an argument but is absent from the expression because the raw density factors
through `t`. No escape Jacobian, `q_L`, uniform convergence, Scheffé, or TV
statement is made.
