# F-derived inverse residual and Gaussian lower bounds

P2NSRSInverseResidualUpper.lean proves a positive-radius actual inverse-cell
bound norm(residual(Xi p)) ≤ L norm(p.fst-projection(target)), with radius and
L extracted from clean geometry and local ownership. The proof obtains C1
of forward∘Xi at the base, derives its local Lipschitz neighborhood, and
retracts only the normal coordinate to the base normal coordinate. This
retraction contracts distance to the base, remains in the owned cell, and
has zero physical residual by the literal stratum recognition theorem.

The second endpoint turns this into a genuine lower Gaussian likelihood at
every positive noise. It supplies no independent evidence/Jacobian floor or
global tail hypothesis. Both main declarations passed a focused Lean check
and normal OLean emission; the final check log is
`todo/G2_INVERSE_RESIDUAL_UPPER_CHECK_20260913.log`. All printed axioms are
propext, Classical.choice and Quot.sound. No additional hypotheses of local
residual comparison or supplied charts occur.
