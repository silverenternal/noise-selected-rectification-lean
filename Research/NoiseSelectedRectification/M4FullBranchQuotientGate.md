# M4 full-branch quotient closure gate

`RadialTwistPreterminalFullBranchQuotientGate.lean` closes one deliberately
narrow algebraic gap in the zero-refresh route. For an arbitrary filter, it
proves that convergence of a retained vector numerator and scalar denominator,
together with vanishing of the complete outside vector numerator and scalar
denominator, implies convergence of the full two-component posterior quotient.
A positive retained limiting denominator also yields an eventual half-floor
for the complete denominator.

The model-specialized theorem applies this to the genuine
`posteriorVelocity`, via the exact core/outside decomposition. It is not a
new field-limit theorem: its four hypotheses are the analytic obligations
that a future moving, branch-complete source split must prove. In particular,
the current scalar actual-kernel tail cannot supply the required vector
outside-numerator limit, and a small source-tail probability cannot replace
the outside numerator/denominator hypotheses. The already formalized
`RadialTwistCM4CoverObstruction` separately shows that the present fixed-gap
and balance-strip estimates do not form a uniform observation-time cover.

Consequently the precise next M4 proof obligation is to construct one named
preterminal topology and moving source decomposition for which all four
component limits hold uniformly enough to use this gate. The remaining
terminal-layer and dynamic-plan limits are untouched.

Validation:

```bash
cd docs/formal_architecture_lean4
lake env lean Research/NoiseSelectedRectification/RadialTwistPreterminalFullBranchQuotientGate.lean
rg -n '\b(sorry|axiom|opaque)\b' \
  Research/NoiseSelectedRectification/RadialTwistPreterminalFullBranchQuotientGate.lean
```
