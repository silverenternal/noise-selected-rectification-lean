# Independent audit: R7 abstract cutoff-scale sign-ratio criterion (2026-09-15)

Status: **passed at its stated conditional cutoff-representation scope.** No
priority, novelty, general noncompact-fibre, Q2, or submission conclusion
follows.

| obligation | result | independent check |
| --- | --- | --- |
| Inner replacement | pass | Rationalization bounds the loss by `(2c0^3)^(-1)E_in=o(M)`. |
| Outer replacement | pass | The integrand is at most `exp(-S/2)`, hence costs `E_out=o(M)`. |
| Scale substitution | pass | Absolute continuity and strict monotonicity of `H` yield `int_0^T h/a_s(H)=A_s(H(T))`. |
| Ratio algebra | pass | `A_s>=M/c1` makes the two absolute errors negligible relative to the denominator. |
| Iff | pass | The forward direction only follows the parameter; the separately assumed full tail coverage correctly supplies the converse. |
| R7 mapping | pass | The prior independent R7 audit contains each required `eta<=1` fact, with no new asymptotic estimate asserted here. |
| Counterexamples | pass | The sparse-block construction has exact block-average reciprocal coefficient one at each `N_k`; dominant half-blocks give ratios `3/5` and `1/3`. The prefactor and inner-loss examples also give the displayed differing ratios. |

The result is correctly limited to a representation already known to have
the cutoff certificate. It must not be promoted to a theorem for general
noncompact fibres until a distinct model verifies these assumptions. R7 stays
`priority_unverified`.
