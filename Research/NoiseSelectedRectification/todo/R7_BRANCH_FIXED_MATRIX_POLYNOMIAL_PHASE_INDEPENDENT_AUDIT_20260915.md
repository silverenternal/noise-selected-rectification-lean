# Independent audit: R7 branch-fixed-matrix polynomial phase (2026-09-15)

Status: **pass for the displayed fixed two-branch Gaussian family.** This
audit independently checks the blueprint and
`R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md`.  It proves
neither a variable-matrix theorem nor a general noncompact-fibre theorem,
and it makes no priority, novelty, journal-fit, or submission claim.

## Setup checked

Fix `d >= 1`, `beta in R`, and fixed `A_+, A_- in GL_d(R)`.  Write

```text
g(x) = exp(-x^2/(2d))(1+x^2)^beta,
F(x,y) = g(x) A_(s(x)) y,
q = d beta,
a_s = |det A_s|^(-1),
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2)(1+t)^(-q).
```

All probability assertions are under the normalized standard Gaussian
product law weighted by `exp(-|F|^2/(2 epsilon^2))`; `L=log(1/epsilon)`.
The convention at `x=0` is immaterial because that event has probability
zero.

## Independent determinant and normalizer calculation

For `C_s=A_s^T A_s`, Gaussian integration in `Y` on branch `s` is

```text
det(I_d + exp(-S_L(t)) C_s)^(-1/2).
```

Factoring `exp(-S_L(t)) C_s` gives, exactly,

```text
det(I_d + exp(-S) C_s)^(-1/2)
 = exp(dS/2) |det A_s|^(-1)
   det(I_d + exp(S) C_s^(-1))^(-1/2).
```

As `exp(dS_L(t)/2)=epsilon^d exp(t/2)(1+t)^(-q)`, the factor
`exp(t/2)` cancels the `X` Gaussian density.  Each *one-sided* branch has
`t=x^2` Jacobian `dt/(2 sqrt(t))`.  Therefore, defining

```text
D_s(v) = det(I_d + exp(v) C_s^(-1))^(-1/2),
K_(s,L) = integral_0^infinity w_q(t)D_s(S_L(t))dt,
```

the independently recovered identity is

```text
Z(epsilon) = epsilon^d/(2 sqrt(2 pi))
             [a_+ K_(+,L) + a_- K_(-,L)].                       (A1)
```

Thus there is one `1/2` for each signed half-line.  Summing identical
branches recovers the static-matrix factor
`epsilon^d/(sqrt(2 pi)|det A|)`, which is a useful factor-of-two check.

For `v<=0` and `v>=0`, respectively, the independently checked cutoff
bounds are

```text
0 <= 1-D_s(v) <= exp(v) tr(C_s^(-1))/2,
D_s(v) <= |det A_s| exp(-dv/2).                                 (A2)
```

The first follows from `1-exp(-u)<=u` and
`log det(I+Q)<=tr Q`; the second follows by factoring
`exp(v)C_s^(-1)`.  Both constants are finite because each `A_s` is fixed
and invertible.

## Root and phase constants

When `q<=1/2`,

```text
S_L'(t) = 1/d - 2 beta/(1+t) > 0   (t>0),
```

with only the critical endpoint equality possible.  Consequently the
positive root is unique and satisfies

```text
T_L = 2dL + 2q log(1+T_L),
T_L/(2dL) -> 1.                                                   (A3)
```

Applying (A2) independently to each branch gives the same leading cutoff
integral, because `D_s(S_L(t))` differs from the scalar soft cutoff only in
fixed branch-dependent bounds.  Directly, dominated convergence proves the
integrable case.  At criticality, use
`S_L(t)=[t-log(1+t)-T_L+log(1+T_L)]/d`; the loss below and tail above the
root are bounded using (A2), while
`integral_0^T w_(1/2)=log(1+T)+O(1)`.  In the subcritical case, a fixed
relative interval below `T_L` has exponentially small loss, the transition
strip has vanishing relative mass as its width shrinks, and (A2) gives an
exponentially controlled exterior tail.  Hence, for each `s`,

| Phase | independently checked `K_(s,L)` asymptotic | resulting `Z` asymptotic |
| --- | --- | --- |
| `q>1/2` | `B(1/2,q-1/2)` | `Z/epsilon^d -> (a_++a_-)B(1/2,q-1/2)/(2 sqrt(2 pi))` |
| `q=1/2` | `log(1+T_L)+O(1)` | `Z/[epsilon^d log(1+T_L)] -> (a_++a_-)/(2 sqrt(2 pi))` |
| `q<1/2`, `kappa=1/2-q` | `T_L^kappa/kappa (1+o(1))` | `Z/(epsilon^d T_L^kappa) -> (a_++a_-)/(2 kappa sqrt(2 pi))` |

This confirms that the phase boundary remains `q=1/2`, equivalently
`beta=1/(2d)`, independently of the two fixed matrices.

## Fibre Jacobian, sign weights, and TV limits

Let `W=F(X,Y)/epsilon`.  On branch `s`, the inverse fibre map is

```text
y = epsilon exp(x^2/(2d))(1+x^2)^(-beta) A_s^(-1)w,
dy = epsilon^d exp(x^2/2)(1+x^2)^(-q)a_s dw.
```

Division by (A1) yields the exact `(x,w)` density

```text
2a_(s(x))(1+x^2)^(-q) phi_d(w)
 exp[-exp(S_L(x^2)) |A_(s(x))^(-1)w|^2/2]
/ [a_+K_(+,L)+a_-K_(-,L)].                                      (A4)
```

This rederivation checks that the determinant prefactor in the Jacobian is
`a_s`, and that it is not duplicated in the residual Gaussian factor.

For the integrable coordinate `r=|x|`, (A4) has the pointwise density limit

```text
(a_s/a) [2(1+r^2)^(-q)/B(1/2,q-1/2)] phi_d(w),
```

where `a=a_++a_-`.  For the critical coordinate
`u=log(1+x^2)/H_L`, `H_L=log(1+T_L)`, the absolute-coordinate Jacobian is

```text
dr/du = H_L/[2 sqrt(1-exp(-H_L u))].
```

Multiplying (A4) gives the exact per-sign density

```text
a_s H_L phi_d(w)
 exp[-exp(S_L(exp(H_Lu)-1))|A_s^(-1)w|^2/2]
/ [(a_+K_(+,L)+a_-K_(-,L)) sqrt(1-exp(-H_Lu))].                 (A5)
```

It tends almost everywhere to `(a_s/a) 1_(0,1)(u) phi_d(w)`.  For the
subcritical coordinate `r=|x|/sqrt(T_L)`, its Jacobian is `sqrt(T_L)`, and
the limiting per-sign density is

```text
(a_s/a) 2 kappa r^(-2q) 1_(0,1)(r) phi_d(w).                   (A6)
```

The residual in (A4)--(A6) tends to one below the root scale and zero above
it, outside the null set `w=0`.  The target masses are one because
`sum_s a_s/a=1`, `integral_0^infinity 2(1+r^2)^(-q)dr=B(1/2,q-1/2)`, and
`integral_0^1 2kappa r^(-2q)dr=1`.  Each prelimit is a probability density
under an invertible change of variables.  Scheffe's lemma therefore proves
the three claimed joint total-variation convergences.

## Fair-sign falsification and scope

The limiting sign law is exactly

```text
p_s = a_s/(a_++a_-)=|det A_s|^(-1)/
      [|det A_+|^(-1)+|det A_-|^(-1)].
```

Thus it is fair exactly when the two absolute determinants agree.  With
`A_-=I_d` and `A_+=2I_d`, it gives
`p_+=2^(-d)/(1+2^(-d))`, which is unequal to `1/2`; this is a valid finite
counterexample to any universal fair-sign claim.

No analytic or constant-level defect was found in the branch-fixed-matrix
blueprint or evidence.  The result remains confined to two *fixed*,
invertible matrices.  Singular branches, `x`-dependent matrices, variable
codimension, direct literature comparison, priority, and manuscript
integration are not certified by this audit.
