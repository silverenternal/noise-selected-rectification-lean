# R7 branch-fixed-matrix polynomial phase blueprint (2026-09-15)

Status: **in_progress, conventional proof target.** This is a fixed finite
dimensional explicit Gaussian family. It neither asserts a general
noncompact-fibre theorem nor establishes novelty, priority, journal fit, or
submission readiness.

## Family and proposed law

Fix an integer `d >= 1`, `beta in R`, and two matrices
`A_+, A_- in GL_d(R)`. Let `X in R` and `Y in R^d` be independent standard
Gaussians. With `s(x)=+` for `x >= 0` and `s(x)=-` for `x<0`, set

```text
F(x,y) = exp(-x^2/(2d)) (1+x^2)^beta A_(s(x)) y,
q = d beta,
a_s = |det A_s|^(-1),
a = a_+ + a_-.
```

Let `P_(d,beta,A_+,A_-,epsilon)` be the normalized Gaussian-product law
weighted by `exp(-|F(X,Y)|^2/(2 epsilon^2))`, and let `Z(epsilon)` be its
normalizer. Put

```text
L = log(1/epsilon),
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2) (1+t)^(-q).
```

For `q <= 1/2`, let `T_L` be the unique positive root of `S_L(T_L)=0`.
The proposed sign law is `p_s=a_s/a`.

| Phase | Normalizer conclusion | Joint TV conclusion |
| --- | --- | --- |
| `q>1/2` | `Z/epsilon^d -> a B(1/2,q-1/2)/(2 sqrt(2 pi))` | `(sgn X, |X|, F/epsilon) -> p \otimes rho_q \otimes N_d`, where `rho_q(dr)=2(1+r^2)^(-q)dr/B(1/2,q-1/2)` on `r>0`. |
| `q=1/2` | `Z/(epsilon^d log(1+T_L)) -> a/(2 sqrt(2 pi))` | `(sgn X, log(1+X^2)/log(1+T_L), F/epsilon) -> p \otimes Unif(0,1) \otimes N_d`. |
| `q<1/2` | with `kappa=1/2-q`, `Z/(epsilon^d T_L^kappa) -> a/(2 kappa sqrt(2 pi))` | `(sgn X, |X|/sqrt(T_L),F/epsilon) -> p \otimes rho_kappa \otimes N_d`, where `rho_kappa(dr)=2 kappa r^(-2q) 1_(0,1)(r)dr`. |

Thus the static-matrix result is the equal-branch case, while the two
matrices induce an arbitrary fixed determinant-weighted sign bias.

## Exact reduction atoms

For `C_s=A_s^T A_s`, define

```text
D_s(v) = det(I_d + exp(v) C_s^(-1))^(-1/2),
K_(s,L) = integral_0^infinity w_q(t) D_s(S_L(t)) dt.
```

The required exact identity is

```text
Z(epsilon) = epsilon^d /(2 sqrt(2 pi))
             [a_+ K_(+,L) + a_- K_(-,L)].                       (B1)
```

For each fixed branch, the static-matrix bounds are

```text
0 <= 1-D_s(v) <= exp(v) tr(C_s^(-1))/2       (v <= 0),
D_s(v) <= |det A_s| exp(-d v/2)              (v >= 0).          (B2)
```

Consequently the existing scalar cutoff argument applies separately to
`K_(+,L)` and `K_(-,L)`; both have the same leading asymptotic. This makes
the branch weights in all three limits exactly `a_s/a`.

## Joint-density atom

After the fibrewise transformation `w=F(x,y)/epsilon`, the exact normalized
`(x,w)` density is

```text
2 a_(s(x)) (1+x^2)^(-q) phi_d(w)
 exp(-exp(S_L(x^2)) |A_(s(x))^(-1) w|^2/2)
 / [a_+ K_(+,L)+a_- K_(-,L)].                                   (B3)
```

The phase coordinates make (B3) converge pointwise to the three displayed
probability densities. Scheffe's lemma then gives the stated total-variation
convergences. The residual matrix appears only inside a factor which tends to
one below the cutoff; it cannot change the limiting normal law.

## Scope checks and disproof boundary

* The two matrices must be fixed and invertible. If one is singular, the
  `d`-dimensional fibre Jacobian used in (B3) is unavailable and the
  epsilon-power can change.
* A matrix field depending on `|x|` needs uniform singular bounds and
  determinant cumulative coordinates; it is not a consequence of this atom.
* Equal determinants give an asymptotically fair sign, even when the matrices
  differ. Unequal determinants give the bias `p_+ != 1/2`; therefore any
  proposed universal fair-sign extension is false. For example,
  `A_-=I_d`, `A_+=2I_d` gives `p_+=2^(-d)/(1+2^(-d))`.

The proof and all constants are to be recorded separately before any
manuscript integration or claim-ledger update.
