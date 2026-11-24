# R7 critical `Dsoft` reflection audit

`R7CriticalEscapeHGAlgebra20260924` now proves the exact real identities
\[
\sqrt{1+e^x}=e^{x/2}\sqrt{1+e^{-x}},\qquad
 e^{-x/2}D_{\rm soft}(-x)=D_{\rm soft}(x).
\]
It also identifies the internal phase cutoff as
`Dsoft (-(g(u)-2*L))` and applies the reflection to obtain
\[
e^{-(g(u)-2L)/2}\,D_{\rm phase}(L,u)=D_{\rm soft}(g(u)-2L).
\]

These are finite-parameter real-algebra facts. They do not perform the
remaining Jacobian/normalizer cancellation into `A/(2*K)*h(u)`, do not
supply a root-derived relation such as `g(A)=2L`, and do not identify any
Lean density with TeX `q_L`, its index/reference convention, a limit,
Scheffé, or TV statement.
