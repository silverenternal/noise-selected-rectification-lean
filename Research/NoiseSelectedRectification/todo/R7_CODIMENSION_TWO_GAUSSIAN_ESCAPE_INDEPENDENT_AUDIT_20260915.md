# Independent audit: R7 codimension-two Gaussian escape (2026-09-15)

Status: **passed for the displayed Borel-coefficient exact family, after a
scope repair to the reusable power-kernel lemma.** This audit proves neither
priority/originality, a general noncompact-fibre theorem, a joint escape-law
or total-variation conclusion, Q2 status, nor submission readiness.

## Exact reduction

For fixed `x`, set `c=b_s(|x|)^2 exp(-x^2/2)/epsilon^2`.  Direct Gaussian
integration gives

```text
(2 pi)^(-1) integral_R2 exp(-(1+c)|y|^2/2) dy = (1+c)^(-1).
```

Thus, with `epsilon=exp(-L)`, multiplication by the `X` density gives

```text
(2 pi)^(-1/2) exp(-x^2/2)/(1+b_s(|x|)^2 exp(-x^2/2+2L))
 = epsilon^2 (2 pi)^(-1/2)/(b_s(|x|)^2+exp(x^2/2-2L)).
```

Splitting `x>0` and `x<0` and making the measure-preserving half-line change
`t=|x|` proves (1) with precisely one copy of each `I_+` and `I_-`.  There is
no omitted factor two.  The point `x=0` has zero Gaussian mass, so the
convention assigning it to the positive branch does not alter the sign law.

## Cutoff and replacement

For `T=2 sqrt(L)`, `S(t)=t^2/2-2L` vanishes at `T`.  If `t=T-u`, then
`S=-Tu+u^2/2<=-Tu/2` on `[0,T]`, whence
`integral_0^T exp(S) dt<=2/T`.  If `t=T+u`, then
`S=Tu+u^2/2>=Tu`, whence
`integral_T^infinity exp(-S) dt<=1/T`.  Both are `o(T)`.

For the exact candidate, `a_s=b_s^2>=c0^2`, and below the cutoff

```text
0 <= 1/a_s - 1/(a_s+exp(S))
   = exp(S)/(a_s(a_s+exp(S))) <= exp(S)/c0^4.
```

Above it, `(a_s+exp(S))^(-1)<=exp(-S)`.  These two displays establish
`I_s=A_s(T)+o(T)` directly, with
`A_s(M)=integral_0^M b_s(t)^(-2)dt`; no unproved invocation of the existing
square-root interface is involved.

The evidence's generalized power-kernel statement originally did not say
that `h` is nonnegative measurable (or otherwise put absolute values in the
two error hypotheses).  Its displayed pointwise inequalities do not support
an arbitrary signed weight.  The source record now requires nonnegative
measurable `h` and finite error integrals.  This repair leaves the candidate
unchanged because it uses `h=1`.

## Normalizer and sign ratio

The two-sided bounds imply
`M/c1^2<=A_s(M)<=M/c0^2`.  Hence both `A_++A_-` and the exact normalizer are
of order `T`, while the two replacement remainders are `o(T)`.  Elementary
cross multiplication therefore gives

```text
I_+/(I_++I_-)-A_+(T)/(A_+(T)+A_-(T)) -> 0.
```

Combining this with the prefactor in the exact reduction proves the stated
sign marginal and, for constant branches, the normalizer in (6).  Since
`L=log(1/epsilon)` ranges over `(0,infinity)` as `epsilon` ranges over
`(0,1)`, `T=2 sqrt(L)` ranges over all positive scales.  This makes the
forward and converse sign-ratio criterion valid, rather than merely valid
along a cofinal sequence.

## Independent numerical replay

Adaptive quadrature of (1), split at `T`, for `(b_+,b_-)=(1,2)` reproduced
the source table exactly to its printed eight decimals:

| `L` | `I_+/T` | `I_-/T` | `I_+/(I_++I_-)` |
| --- | ---: | ---: | ---: |
| 4 | 0.99297722 | 0.26945190 | 0.78656077 |
| 9 | 0.99871286 | 0.25916119 | 0.79396889 |
| 16 | 0.99959668 | 0.25526322 | 0.79658030 |
| 25 | 0.99983522 | 0.25340251 | 0.79780173 |

The limiting values are `1`, `1/4`, and
`1/(1+1/4)=4/5`; this replay checks arithmetic only and is not a proof.

## Scope and literature boundary

The one-normal-coordinate falsification is correct: its inner approximation
is proportional to `epsilon exp(-x^2/4)`, which is integrable, so it has an
ordinary `O(epsilon)` contribution and cannot yield this escape mechanism.
The balance relation is `d gamma=1/2` for a coefficient
`exp(-gamma x^2)` in `d` Gaussian normal directions, which the candidate
satisfies with `(d,gamma)=(2,1/4)`.

The audited source comparisons remain bounded: the checked Hwang record
excludes its compact/finitely-component theorem scope, and the checked
Hult--Lindskog record concerns fixed-measure regular variation.  The already
recovered Richter record is adverse context for generic Gaussian escape but
does not supply this normalized likelihood family.  These non-inclusions do
not constitute an exhaustive search or establish firstness.  The candidate
therefore remains `priority_unverified`, unintegrated, and without any Q2 or
submission disposition.
