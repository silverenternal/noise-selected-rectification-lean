# R2 finite-tail supercritical explicit constant evaluation

Status: **passed independently audited finite-tail scalar proof atom.**
This refines the already audited finite-tail supercritical theorem by
evaluating its one-sign integral. It is an exact calculation in the same
Gaussian product model; it is not a general noncompact theorem, a novelty
claim, or submission evidence.

## Statement

For `beta>1/2` and `c in R`, write

```text
w_(beta,c)(u) = exp(-u/2) / sqrt(1+exp(-2 beta u+2c)).
```

Then

```text
integral_R w_(beta,c)(u) du
 = C_beta exp(-c/(2 beta)),

C_beta = B((2 beta-1)/(4 beta), 1/(4 beta)) / (2 beta).
```

Consequently, in the finite-tail theorem with limits `q_-`, `q_+`, the
supercritical limiting sign probability is

```text
P(sign=s) = exp(-q_s/(2 beta)) /
            (exp(-q_-/(2 beta))+exp(-q_+/(2 beta))).
```

## Proof

Set `r=exp(2 beta u-2c)`. Then

```text
u = (log r+2c)/(2 beta),     du=dr/(2 beta r),
```

and direct substitution gives

```text
w_(beta,c)(u) du
 = exp(-c/(2 beta))/(2 beta)
   r^(-1/(4 beta)-1/2) (1+r)^(-1/2) dr.
```

Put

```text
a = (2 beta-1)/(4 beta),    b=1/(4 beta).
```

The power of `r` is `a-1`, while `(1+r)^(-1/2)` is
`(1+r)^(-(a+b))`, since `a+b=1/2`. The hypothesis `beta>1/2` gives
`a>0`, and `b>0`; the Euler beta integral therefore applies and proves the
displayed identity. Summing the two sign integrals cancels the shared
positive `C_beta` in the normalized sign marginal.

For the diagnostic asymmetric example `beta=1`, `q_+=1`, `q_-=-1`, the
formula gives

```text
P(sign=+) = exp(-1/2)/(exp(1/2)+exp(-1/2)) = 1/(1+e),
```

which agrees with the numerical value recorded in
`R2_FINITE_TAIL_SUPERCRITICAL_TV_SELF_AUDIT_20260914.md`. The numerical match
is not used in the proof.

A 50-decimal direct quadrature cross-check of the one-sign integral against
the Beta expression gave:

| `beta` | `c` | direct integral | Beta expression | absolute difference |
| ---: | ---: | ---: | ---: | ---: |
| 1 | -1 | 6.113704715866495900081227790970730649493 | 6.113704715866495900081227790970730649493 | `1.07e-50` |
| 1 | 1 | 2.249106274360178072388327999629605541548 | 2.249106274360178072388327999629605541548 | `0` |
| 0.75 | 0.4 | 4.295884040066280012029684298360889841913 | 4.295884040066280012029684298360889841913 | `1.07e-50` |

This checks the sign and scale of the substitution across two values of
`beta`; it is diagnostic only and leaves the independent-audit status
unchanged.

## Boundary

This calculation requires finite values `q_s` and `beta>1/2`. It does not
prove the total-variation theorem by itself; that theorem remains supported
by `R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md` and its independent
audit. Its independent check is recorded in
`R2_FINITE_TAIL_SUPERCRITICAL_REFINEMENTS_ADVERSARIAL_AUDIT_20260914.md`.
