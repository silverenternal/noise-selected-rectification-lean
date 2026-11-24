# G3 local atom blueprint — posterior velocity parameter continuity

## Target

Extract the independently checkable preterminal atom already implemented in
`RadialTwistPosteriorVelocityParameterContinuity.lean`: for fixed `κ`, the
actual numerator/denominator quotient is continuous in `(c,t,z)` on
`c > 0, t < 1`, and hence on compact denominator cylinders.

## Proof route

1. Use source-integral dominated convergence for the numerator and denominator.
2. Use strict positivity of the genuine denominator to obtain continuity of its
   reciprocal.
3. Assemble the quotient by scalar multiplication.

This is a fixed positive-refresh, preterminal continuity statement. It does
not construct a posterior curve in time, prove a uniform `c → 0` limit, or
identify a weak PDE/RLF.
