# R7 full escape / scalar q interface — source and semantic audit

The active source, `manuscript/r2_beta_phase/log_tail_section.tex`, defines:

| Source item | Lean item | checked bridge |
| --- | --- | --- |
| `h(u)=(1-e^{-u})^{-1/2}` | `criticalEscapeH u` | definition |
| `g(u)=e^u-1-u` | `criticalEscapeG u` | definition |
| `D(s)=(1+e^s)^{-1/2}` | `criticalEscapeDsoft s` | definition |
| `K_L` in (1), at `alpha=1/2` | `scalarEquation49K L (1/2)` | literal `Ioi 0` integrand; `scalar_iteratedGaussianTiltNormalizer_eq_equation49` |
| `A_L=log(1+T_L)` and root equation | `A=log(1+T)`, `scalarLogTailPhase ... T=0` | `criticalEscapeG_eq_two_mul_L_of_scalar_root_escapeScale` |
| scalar (17) `q_L(r)` | `criticalSourceQL L A r` | definition with the four preceding identifications |

The actual Lean normal marginal is not assumed: on `t>0`,
`taggedNormalMarginal (D L (1/2))` has the evaluated normalizer/outer-Gaussian
/normal-fibre expression from
`taggedNormalMarginal_D_eq_normalizer_mul_outer_mul_gaussianFactor`.  The
actual `t=exp(A*r)-1` square/log Jacobian is then combined through the
registered full escape reference fibre and h/g cancellation chain.

Reference normalization is also checked.  TeX states an independent fair
sign and a scalar density `q_L(r)dr`; Lean's `escapePositiveReference` is
counting measure on `Bool` times Lebesgue on `r>0`.  Hence each Lean sign
branch has density `q_L/2`, exactly the conclusion of the new theorem.  This
is a reference conversion, not a silent equality of one branch with a scalar
density.

The formal result only binds this source transcription to the displayed TeX
formula under an explicit cutoff/root-scale premise.  It does not establish a
new external TeX identifier, choose roots, provide a discrete manuscript
sequence, or prove any integral or limiting claim.
