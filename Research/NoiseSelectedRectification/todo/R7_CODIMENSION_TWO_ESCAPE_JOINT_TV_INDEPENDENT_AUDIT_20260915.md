# R7 codimension-two escape joint-TV independent audit (2026-09-15)

Status: **passes for the displayed exact Borel Gaussian family after the
linear-coordinate falsifier was made quantitative.** This audit does not
establish priority, novelty, a general noncompact-fibre theorem, Q2 status,
or submission readiness.  It does not integrate the atom into a manuscript.

## Object audited

The audited statement is
`R7_CODIMENSION_TWO_ESCAPE_JOINT_TV_EVIDENCE_20260915.md`.  Let
`X` be standard normal, `Y` be a two-dimensional standard normal, and

```text
a_s(t)=exp(-t^2/4)b_s(t),       F_b(X,Y)=a_s(|X|)Y,
0<c0<=b_s<=c1,
L=log(1/epsilon),               T=2 sqrt(L).
```

The claim concerns only the measurable variables `(U_epsilon,W_epsilon)`,
where `U_epsilon` is the stated branchwise cumulative reciprocal-square
coordinate on `|X|<=T` with tail clipping and `W_epsilon=F_b/epsilon`.

## Exact density and normalization

On either half-line, put `t=|x|` and
`w=a_s(t)y/epsilon`.  Then

```text
dy=epsilon^2 exp(t^2/2)b_s(t)^(-2) dw,
phi_1(t) phi_2(y) exp(-|w|^2/2) dy
 = epsilon^2/sqrt(2 pi) b_s(t)^(-2)
   phi_2(w) exp(-epsilon^2 exp(t^2/2)|w|^2/(2b_s(t)^2)) dt dw.
```

Thus the audited `r_s(t,w)` is exactly
`exp(-exp(S_L(t))|w|^2/(2b_s(t)^2))`, with
`S_L(t)=t^2/2-2L`; all factors of `2 pi`, `epsilon`, and the two signs are
correct.  Since in dimension two

```text
integral phi_2(w) r_s(t,w) dw
 = (1+exp(S_L(t))/b_s(t)^2)^(-1),
```

the normalizer is exactly

```text
Z_b(epsilon)=epsilon^2/sqrt(2 pi) I,
I=sum_s integral_0^infinity dt/(b_s(t)^2+exp(S_L(t))).
```

There is no missing factor two: each sign contributes one parametrized
half-line.

## Deficit, tail, and TV calculation

For `q=exp(S_L(t))/b_s(t)^2`, normal integration gives
`integral phi_2(1-r_s)=q/(1+q)<=exp(S_L(t))/c0^2` below the cutoff.  Also

```text
integral_0^T exp(S_L(t))dt <= 2/T,
integral_T^infinity exp(-S_L(t))dt <= 1/T.
```

The first follows from `S_L(T-u)<=-Tu/2`; the second from
`S_L(T+u)>=Tu`.  After including the two signs and the outer
`b_s^(-2)` factor, this proves precisely

```text
D <= 4/(c0^4 T),       J <= 2/T.
```

The identity `I=B-D+J` is exact, where
`B=A_-(T)+A_+(T)`.  In particular `|I-B|<=D+J`, and, eventually,
`I>=T/c1^2` because `B>=2T/c1^2`.

For Borel `b_s`, each `A_s` is absolutely continuous and strictly
increasing.  Its inverse on its range is Borel (indeed continuous), and the
one-dimensional absolutely-continuous change-of-variables formula sends
`b_s(t)^(-2)dt` to `B du`.  Hence the non-atomic interior density relative to
`du phi_2(w)dw` is `(B/I)r_s(t_s(u),w)`.  Tail clipping creates a singular
component of exact mass `J/I`, supported at `u=p_-` or `u=1`.

Using `0<=r_s<=1`, its interior L1 distance plus this singular mass yields

```text
d_TV <= (|B-I|+D+J)/(2I)
      <= (D+J)/I
      <= (4/c0^4+2)c1^2/T^2.
```

This checks the stated joint, rather than marginal, total-variation bound.
All maps used are Borel under the stated Borel assumptions; no chart,
geometric-fibre, or general-measurable-space assertion is implicit.

## Linear-coordinate boundary

The prior record named an alternating dyadic coefficient but did not display
the two distinct subsequential laws.  It is now repaired there.  For the
same coefficient on both signs, `T_n=2^(2n)` gives
`A(T_n)/T_n -> 1/2` and inner mass of `[1/2,1]` tending to `1/4`, whereas
`T'_n=2^(2n+1)` gives `A(T'_n)/T'_n -> 3/4` and that mass tending to `2/3`.
The proved `O(T^(-2))` replacement transfers the discrepancy to the actual
tilted law.  Therefore the asserted failure of a universal linear scaling is
valid at the claimed Borel scope.

## Disposition

The exact finite-dimensional joint-TV atom passes this independent audit.
It is integrated and `priority_unverified`; readable theorem-level
comparison, priority, Q2 fit, and any submission decision remain separate
open gates.
