# R2 finite-tail supercritical TV author self-audit

Status: **author self-audit passed; independent adversarial audit still
required.** This is a fresh check of
`R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md`; it is not an
independent proof review and does not promote the result from `audit_pending`.

## Exact change-of-variables check

With `a=L/beta`, on the sign branch `x=s sqrt(a+u)`,

```text
phi(x) dx = exp(-a/2)/(2 sqrt(2 pi a))
             exp(-u/2)(1+u/a)^(-1/2) du.
```

The likelihood denominator becomes exactly
`sqrt(1+exp(-2 beta u+2q(s sqrt(a+u))))`. Summing the two signs therefore
gives the repair note's `J_L` and its prefactor in equation (2). Since
`exp(-a/2)=epsilon^(1/(2 beta))` and `a^(-1/2)=sqrt(beta/L)`, this also
reproduces the displayed evidence coefficient
`sqrt(beta)/(2 sqrt(2 pi))`; no sign or factor-two correction is needed.

## Tail and endpoint check

For `u<0`, the denominator inequality gives the integrand bound
`exp(M)exp((beta-1/2)u)` before the moving square-root factor. On
`[-a/2,-B]` that factor is at most `sqrt(2)`; on the endpoint interval, the
substitution `v=a+u` gives

```text
sqrt(a) exp(-c a) integral_0^(a/2) v^(-1/2) exp(c v) dv
 <= C a exp(-c a/2),  c=beta-1/2>0.
```

The last, intentionally non-sharp, bound follows by replacing
`exp(c v)` by `exp(c a/2)` and integrating `v^(-1/2)`. It tends to zero and
is sufficient for the moving-endpoint contribution. The positive tail is
bounded by `exp(-u/2)`. These estimates give the required uniform tightness
of the unnormalised densities.

## Limit and TV check

Finite one-sided limits of `q` are uniform beyond a tail threshold. Hence on
each fixed compact `u` interval, `q(s sqrt(a+u))` converges uniformly to
`q_s`, while `(1+u/a)^(-1/2)` converges uniformly to one. Compact convergence
plus the preceding tails proves `J_L -> I`. The normalized prelimit and limit
functions both have mass one on the two-sign counting-times-Lebesgue space,
so their almost-everywhere convergence is sufficient for Scheffe's lemma.

## Numerical cross-check of the transformation

For the asymmetric finite-tail example `beta=1` and `q(x)=tanh(x)`,
50-decimal `mpmath` quadrature gives

```text
I_+ = 2.2491062743601780724,
I_- = 6.1137047158664959001,
I_+/(I_++I_-) = 0.26894142136999512075.
```

The original `x` integral was split around both escaping peaks
`+-sqrt(a)` before comparison with equation (2). The results were:

| `L` | `J_L/I` | positive-sign mass | relative error: original evidence vs. (2) |
| ---: | ---: | ---: | ---: |
| 20 | 1.02195906285 | 0.258984694198 | `2.15e-31` |
| 50 | 1.00611340428 | 0.265006606640 | `5.99e-38` |
| 100 | 1.00267571793 | 0.266977244715 | `1.31e-38` |

This confirms the branch Jacobian and the direction of the unequal-sign
limit in one non-even example. Numerical quadrature is not proof and is not
used to change the audit status.

## Disposition

No error was found in the transformed density, evidence constant, endpoint
bound, use of finite tail limits, or TV topology. The result nevertheless
remains `audit_pending`: an independent reader must still test this argument
without relying on the present self-audit.
