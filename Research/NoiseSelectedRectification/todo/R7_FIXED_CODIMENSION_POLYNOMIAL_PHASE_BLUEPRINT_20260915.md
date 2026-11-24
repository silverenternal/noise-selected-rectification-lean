# R7 fixed-codimension polynomial phase blueprint (2026-09-15)

Status: **passed scoped proof and integrated manuscript theorem.** The proof
DAG below is completed for the displayed fixed-`d`, fixed-`beta` Gaussian
family and is integrated in
`manuscript/r2_beta_phase/log_tail_fixed_codimension_polynomial_phase_extension.tex`.
The independent assembled-source audit is
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`.
This remains neither a priority claim nor a submission claim.

## Exact candidate

Fix an integer `d >= 1` and `beta in R`. Let `X in R` and `Y in R^d` be
independent standard Gaussians and define

```text
F_(d,beta)(x,y) = exp(-x^2/(2d)) (1+x^2)^beta y.
```

Weight their joint law by `exp(-|F_(d,beta)|^2/(2 epsilon^2))`. Set

```text
L = log(1/epsilon),
q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2) (1+t)^(-q).
```

Let `P_(d,beta,epsilon)` be the normalized probability law obtained from
the standard Gaussian product law of `(X,Y)` by this weight, and let
`Z_(d,beta)(epsilon)` be its normalizer. Every convergence statement below
is under `P_(d,beta,epsilon)` as `epsilon` tends to zero.

Direct integration in `Y`, followed by `t=x^2`, gives the exact reduction

```text
Z_(d,beta)(epsilon) = epsilon^d / sqrt(2 pi) K_L,
K_L = integral_0^infinity w_q(t) (1 + exp(S_L(t)))^(-d/2) dt.
```

The candidate theorem is the following three-phase law.

1. If `q > 1/2`, then
   ```text
   Z / epsilon^d -> B(1/2,q-1/2)/sqrt(2 pi),
   (X,F/epsilon) ->_TV p_q(x) dx tensor N_d(0,I_d),
   p_q(x) = (1+x^2)^(-q)/B(1/2,q-1/2).
   ```
2. If `q = 1/2`, let `T_L` be the unique positive root of `S_L(T_L)=0` and
   `A_L=log(1+T_L)`. Then
   ```text
   Z /(epsilon^d A_L) -> 1/sqrt(2 pi),
   (sgn X, log(1+X^2)/A_L, F/epsilon)
     ->_TV Unif{-1,+1} tensor Unif(0,1) tensor N_d(0,I_d).
   ```
3. If `q < 1/2`, put `kappa=1/2-q` and let `T_L` be the unique positive root
   of `S_L(T_L)=0`. Then
   ```text
   Z /(epsilon^d T_L^kappa) -> 1/(kappa sqrt(2 pi)),
   (X/sqrt(T_L),F/epsilon)
     ->_TV kappa |z|^(-2q) 1_{|z|<1} dz tensor N_d(0,I_d).
   ```

The `d=1` statement must recover the existing literal polynomial theorem.
The bounded fixed-codimension theorem is only the `beta=0` subcritical member;
it does not supply the polynomial phase transition.

## Finite proof DAG

1. **Exact Gaussian reduction.** Check the determinant factor and the single
   `t=x^2` copy, yielding `K_L` above.
2. **Root and scale.** For `q <= 1/2`, prove `S_L` is strictly increasing and
   `T_L/(2dL)->1`; at `q=1/2`, prove
   `T_L=2dL+log(2dL)+o(1)`.
3. **Normalizer trichotomy.** Use dominated convergence for `q>1/2`; use the
   `u=log(1+t)` coordinate and bounded cutoff errors for `q=1/2`; for
   `q<1/2`, use a relative cutoff strip and regular variation of `w_q`.
4. **Joint density.** Under `W=F/epsilon`, derive the exact `(x,w)` density
   with residual multiplier `exp(-exp(S_L(x^2)) |w|^2/2)`.
5. **TV limits.** Establish almost-everywhere limits in the three displayed
   coordinates and apply Scheffe only after normalizer convergence and unit
   mass are verified.
6. **Specialization and falsification.** Check `d=1`, `beta=0`, and a
   wrong threshold `beta=1/2` at `d>1`; the latter must fail by the integrable
   criterion `q>1/2`.

## Retirement conditions

Retire or narrow the candidate if any of the following fails: the exact
prefactor has an extra sign/codimension factor; `S_L` lacks the required
monotonicity in a stated regime; the transformed densities do not have the
claimed normalized limits; or the result is merely a literal restatement of
an already active fixed-`d` theorem. A passed local atom cannot promote R7
priority or submission status.
