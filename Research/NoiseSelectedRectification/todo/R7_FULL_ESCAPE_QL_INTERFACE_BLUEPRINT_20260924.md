# R7 full escape / scalar q interface — blueprint

**Stage:** 03 exact finite-parameter density interface.

At critical exponent, begin with the literal full `D` normal marginal, not the
selected candidate `Q`.  Reuse its evaluated positive-square fibre, then the
literal square/log Jacobian, and finally the proved physical-normalizer to
equation-(49) normalizer equality.

The source scalar density is transcribed in Lean as
`criticalSourceQL L A r = A*h(A*r)*Dsoft(g(A*r)-g(A))/K_L`.
The required cutoff relation is explicit: `g(A)=2*L`.  Prove that the actual
`Bool × Lebesgue` density is `ofReal (criticalSourceQL / 2)` on every positive
branch.  The division by two must remain explicit because the source uses a
fair sign with a scalar `r` density, while Lean uses counting measure on both
Boolean signs.

No root construction, natural indexing, integration, convergence, Scheffé,
or total-variation conclusion is part of this atom.
