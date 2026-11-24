# R7 critical escape real-factor cancellation — blueprint

**Lean-facing atom.** For real `L A u`, assume `0 < u` and
`0 < scalarEquation49K L (1/2)`.  The four real factors below satisfy
\[
 \frac{A e^u}{2\sqrt{e^u-1}}
 \left(\frac{e^{-L}}{\sqrt{2\pi}}K_L(1/2)\right)^{-1}
 \frac{e^{-(e^u-1)/2}}{\sqrt{2\pi}}
 S_L(u)
 =\frac{A}{2K_L(1/2)}h(u)D_{\rm soft}(g(u)-2L).
\]
Here every symbol is the local Lean definition in
`R7CriticalEscapeHGAlgebra20260924`.

**Predecessors.** The existing phase reflection theorem
`criticalEscapeSoftCutoff_reflected`; positivity of the normalizer is supplied
as an explicit hypothesis rather than inferred from this algebra atom.

**Proof skeleton.** (1) square the positive sides to establish
`√(exp u−1)=exp(u/2)√(1−exp(−u))`; (2) rewrite the Jacobian through `h`; (3)
cancel the two `√(2π)` factors using positivity; (4) merge exponentials; (5)
apply phase reflection.

**Retirement/falsification gate.** The statement becomes invalid without
`u>0` (the real square-root/Jacobian carrier changes) or normalizer positivity
(the inverse cancellation is unjustified). It is only a real identity; an
`ENNReal.ofReal` lifting requires separately proving all relevant real factors
nonnegative and respecting ENNReal inversion.
