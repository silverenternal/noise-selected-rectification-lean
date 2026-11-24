# Supercritical diagonal and parity paths: model-assisted adversarial audit

Date: 2026-11-24. Reviewed `working-review-draft/main.tex`, SHA-256
`403bf1ff13879a221af0a3c9bf4882be8bffc70f1d5dec25e37ffeecdf959907`,
Theorems `thm:supercritical-diagonal`, `thm:supercritical-paths`, and their
named selection and normal-coordinate inputs. This is a model-assisted
mathematical audit, not independent human review or Lean verification. It
checks the stated reductions assuming the cited predecessor results; it does
not re-prove the global selection theorem or the global geometric estimates.

## Result and scope

No counterexample or missing quantifier was found in the stated diagonal and
path conclusions under the hypotheses inherited from
`thm:selected-flow-paths`. In particular, these are **simultaneous
small-noise limits** with `N_epsilon epsilon² -> infinity`; dropping the
profile assumptions, taking a fixed-noise limit, or adding time zero is not
justified by these proofs. The whole-plane conclusion uses the separate fact
that the basin-complement probability tends to zero, not a claim that every
fixed-noise draw lies in the basin.

## Checked interfaces and estimates

1. **Predecessors and conditioning.** The inherited profile hypotheses are
   those of `thm:global-selection` (the `C³` map-side class) plus global
   boundedness. `thm:normal-coordinate-law` supplies
   `(X_0,U_epsilon) => (S,U)` under the basin-conditioned law, where
   `U_epsilon=Y_0/epsilon` and `U` has an absolutely continuous even
   density. The same theorem and weak selection give
   `mu_epsilon(A^c)->0` for `A=R x (-1,2)`. Consequently the difference
   between the conditioned and full-plane input laws is exactly
   `mu_epsilon(A^c)` in the usual `sup_B |P(B)-Q(B)|` convention, and
   deterministic measurable pushforward cannot increase it. This
   argument is simultaneous in epsilon and does not say that the
   fixed-epsilon full-plane orbit converges.
2. **Uniform inverse-square expansion.** For `|u|<=R`, small epsilon and
   `z_j=p^(2j)(epsilon u)`, the exact multiplier is
   `1-2 z_j²+z_j³`, which is strictly between 0 and 1 for nonzero
   `|z_j|<1/2`. Thus the even iterates retain their sign, never hit zero,
   and satisfy `|z_j|<=epsilon R` for every `j`, including times much
   longer than `epsilon^-2`. Analytic expansion on a fixed neighborhood
   yields `(z_{j+1}^-2-z_j^-2)=4-2z_j+O(z_j²)=4+O_R(epsilon)`, with a
   constant independent of `j`. This uniformity is what makes summation to
   an arbitrary `N_epsilon` valid, rather than an illicit extension of
   the fixed finite-time Euler error.
3. **Diagonal parity.** For `N=2k`, division of the summed identity by
   `N` gives `z_k^-2/N = (N epsilon²u²)^-1 + 2 + O_R(epsilon)`.
   Uniformly for `delta<=|u|<=R`, the first term vanishes and inversion
   gives `sqrt(N) z_k -> sgn(u)/sqrt(2)`. For `N=2k+1`, the factor
   `p(z_k)=-z_k(1-z_k)` flips the sign, with magnitude ratio tending to
   one; replacing `2k` by `2k+1` does not change the limit. If parity
   varies, each parity-restricted subsequence has the same *marginal*
   symmetric two-point limit, although the signed joint limit with `U`
   depends on parity.
4. **Fibre alignment without a hidden global modulus.** For both parities,
   `|y_n|<=epsilon R(1+epsilon R)` and for `n>=2`,
   `|x_{n-1}|<=||g||_infinity epsilon R(1+epsilon R)`, uniformly in
   arbitrary `x_0`. For the late nonzero normal iterates, the exact identity
   `x_n/y_n=g(x_{n-1})/(y_{n-1}-1)` therefore tends uniformly to `-g(0)`
   by continuity *at zero*. It is not necessary to assume global uniform
   continuity or a derivative bound. The nonzero denominator and base
   coordinate follow from the annulus restriction and the local multiplier.
5. **Path uniformity and interpolation.** For all grid points in a fixed
   compact interval containing `[a,b]` and bounded away from zero,
   `z_j^-2/N=2t_j+O((N epsilon² delta²)^-1+epsilon)` uniformly on the
   normal annulus. The map `x -> x^-1/2` is uniformly continuous on the
   resulting compact positive range. The even and odd vector grid values
   approach opposite `sgn(u)v_g/sqrt(t_j)`. Since these target curves are
   uniformly continuous on `[a/2,2b]` and grid spacing `2/N` tends to
   zero, adjacent-grid linear interpolation converges uniformly, including
   both endpoints; for small epsilon the neighboring indices are positive.
6. **Annulus truncation and joint law.** Absolute continuity gives
   `P(U=0)=0` and no mass on fixed annulus boundaries. Tightness makes
   `P(delta<=|U_epsilon|<=R)` arbitrarily close to one for suitable
   `delta,R` asymptotically. Uniform convergence of the path maps for all
   `x_0` on this normal annulus, together with weak convergence of
   `(X_0,U_epsilon)`, gives the joint path-space convergence; discontinuity
   of `sgn` at zero is harmless only because the limit charges zero with
   probability zero. The claimed result is for fixed `0<a<b<infinity`,
   not uniform over a family with `a` decreasing to zero.
7. **Why `t=0` cannot simply be added.** Let `c_epsilon=epsilon sqrt(N)`;
   then `c_epsilon->infinity`. From `U_epsilon=>U` and `P(U=0)=0`, for
   every fixed `M`, `P(|sqrt(N)Y_0|<=M)=P(|U_epsilon|<=M/c_epsilon)->0`.
   Hence the even path evaluated at time zero is not tight; convergence in
   `C([0,b],R²)` cannot hold with this scaling. The singular limiting curve
   is thus accompanied by an actual non-tight endpoint, not merely an
   inconvenient display formula.

The manuscript's restriction to fixed positive-time intervals and its
separation of direct diagonal limits from iterated limits are therefore
essential. Independent human scrutiny of both these results and the cited
selection theorem remains outstanding.
