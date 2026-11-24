# QT13: nonperiodic root-box extension and editorial recommendation

2026-11-24. Reviewed working `main.tex` SHA-256
`462f9bd6674b697b9ce0fbfd92836edf8c621cff187196eb32733a9b868b1286`,
particularly its map-side assumptions, `lem:geometry`, its evidence limit,
and the scalar basin proof. This is a model-assisted proof candidate and
editorial analysis, not independent human review, a Lean proof, or a claim
of external novelty. No manuscript source or frozen attachment is changed.

## Exact extension supported by the current assumptions

Assume the exact hypotheses of `thm:global-selection`: `g` is `C^3`, its
nonempty zero set `Z_g` has separation at least `d`, and there are common
`c,rho>0` with `rho<d/4`, `rho<=1/4` and `|g(z+u)|>=c|u|` for all
`z in Z_g`, `|u|<=rho`. Let `I_z=(z-rho,z+rho)×(1-rho,1+rho)` and
`I=union_z I_z`, and let `Q_epsilon` be the existing full-plane
`mu_g,epsilon` conditioned on `I`; let `J_epsilon=z` on `I_z`. Since the
cells are disjoint this is well-defined. Give `Z_g` the discrete topology.
Define

`b_z = exp(-(z²+1)/2)/|g'(z)|`, `B=sum_z b_z`.

Then `0<B<infinity` and, under `Q_epsilon`,

`(J_epsilon, F_g(X_0,Y_0)/epsilon) => (J,G)`,

where `P(J=z)=b_z/B` and `G` is an independent standard Gaussian in `R²`.
For fixed `a>0` let

`T_epsilon,a=min{n>=0: |pi_2(F_g^n(X_0,Y_0))|<=a epsilon}`.

The minimum is finite on `I`; when `a epsilon<1-rho`, `Q_epsilon(T=0)=0`,
and for each fixed root `z`,

`Q_epsilon(J_epsilon=z, T_epsilon,a=1) -> (b_z/B) P(|G_2|<=a)`.

In particular `Q_epsilon(T=1)->P(|G_2|<=a)`. With the main text's evidence
coefficient `A_g`, its already-proved `Z_g,epsilon/epsilon->A_g>0`
also implies `mu_g,epsilon(I)=epsilon B/A_g+o(epsilon)`. This is a
conditional rare-branch statement, not an unconditioned Gaussian limit or
an atomic total-variation limit. The exterior gap is part of the cited main
hypotheses and the global evidence conclusion, but is not needed for the
conditional numerator calculation itself.

## Weighted proof and root-family tail

Differentiating the uniform coercivity at each root gives
`|g'(z)|>=c`; the existing `C^3` is more than sufficient, and **no extra
uniform global derivative bound or extra `C^1` hypothesis** is needed. The
existing `lem:geometry` gives `sum_z exp(-z²/4)<infinity`. Consequently
`0<B<=exp(-1/2)c^(-1) sum_z exp(-z²/2)<infinity`.

For a bounded continuous test `H` on the discrete product `Z_g×R²`, let
`N_epsilon(H)` be the integral of `H(z,F_g(x,y)/epsilon)` against the
unnormalized full-plane density over the disjoint cells, summed over `z`.
On cell `I_z`, write `x=z+epsilon v`, `y=1+epsilon w` and extend the
rescaled integrand by zero outside its transformed cell. Since
`y>=1-rho>=3/4`, the residual factor satisfies

`exp(-|F_g|²/(2 epsilon²)) <= exp(-(9/32)(c²v²+w²))`.

Inside the same cell, the Gaussian prior's x factor satisfies
`exp(-(z+epsilon v)²/2)<=exp(-((|z|-rho)_+)²/2)`; drop its y factor.
Thus, after division by `epsilon²`, the absolute test integrand is at most

`||H||_infinity/(2pi) * exp(-((|z|-rho)_+)²/2)`
`    * exp(-(9/32)(c²v²+w²))`.

The uniform root weight is bounded by
`exp(rho²/2) exp(-z²/4)`, so this majorant is summable over all `z` and
integrable over `R²`, independently of epsilon. For every fixed `z,v,w`,
the transformed-cell indicator tends to 1, the prior tends to
`(2pi)^(-1) exp(-(z²+1)/2)`, and
`F_g(z+epsilon v,1+epsilon w)/epsilon -> (g'(z)v,w)`. Counting-measure
and Lebesgue dominated convergence therefore give

`N_epsilon(H)/epsilon² -> sum_z b_z E[H(z,G)]`.

The change of variable in the limit has absolute Jacobian `|g'(z)|`,
including negative derivatives. Taking `H=1` gives
`N_epsilon(1)/epsilon²->B`; dividing proves the joint weak convergence.
The same estimate makes the countable label tight quantitatively: for all
sufficiently small epsilon and every finite set `K subset Z_g`,

`Q_epsilon(J_epsilon notin K)`
` <= (32 exp(rho²/2)/(9 c B)) sum_{z notin K} exp(-z²/4)`.

Here `16/(9c)` is the integral of the Gaussian majorant including `1/(2pi)`;
the additional factor 2 comes from `N_epsilon(1)/epsilon²>=B/2`. The tail
converges to zero as `K` exhausts the countable roots.

Finally, every root-box base coordinate lies in `(3/4,5/4) subset (-1,2)`.
The scalar basin proof in the manuscript establishes `p^n(y)->0` on
`(-1,2)` for `p(y)=y(y-1)`. This concerns the base coordinate alone and
holds regardless of whether `g` is bounded; every finite iterate is
well-defined for the present real-valued `C^3` profile. Hence the first
entry into any positive-radius base target is finite. If
`a epsilon<1-rho`, the time-zero event is empty and the time-one event is
exactly `|pi_2(F_g(X_0,Y_0))/epsilon|<=a`. Apply the joint limit and the
Gaussian-null boundary `{|G_2|=a}` to obtain both fixed-label and marginal
limits. No assertion of full-plane orbit convergence follows without the
separate conditions used in that theorem. In particular, do not extend the
paper's two-coordinate parabolic-path result to unbounded `g` merely from
this base-coordinate argument.

## Scope and editorial recommendation

The 2026-11-24 periodic candidate and second-stage root-label result both
assume a periodic catalogue. The extension above instead uses the exact
periodicity-free hypothesis already carried by the main theorem, including
its genuinely nonperiodic examples. Its conditional first-image Gaussian
and `T=1` observation are different mathematical statements from the
existing root-label atomic law and the unconditioned full-posterior path
limit. The overlap comparison is limited to inspected project materials;
there is no literature-wide novelty claim.

**Recommendation for the H+6 scope decision:** retain QT12 as the only
additional candidate *main theorem*, and provisionally favor the above
result as a short auxiliary conditional corollary only if its proof is
independently scrutinized and the existing proof can be compressed by citing
`lem:geometry` and the evidence asymptotic. It directly connects the otherwise
vanishing root branch to one-step dynamics under the paper's own nonperiodic
class; this is stronger thematic value than simply repeating the second-stage
atomic root label. The periodic standalone proof is three pages, so a one- or
two-page integration is a realistic editorial target, not a measured final
page count. Avoid adding a separate long-time path theorem or changing the
abstract/cover letter before proof and scope review. Explicitly label the
conditioning, event `T=1`, rare probability, and lack of Lean coverage.

If the human-reader window cannot cover the additional statement or a gap is
found, apply QT13's stated fallback: keep the figure and numerical/overlap
checks, retain this result only in internal notes, and do not describe it as
part of the submission. The original run's 5% gate failed as recorded in
`QT13_ORIGINAL_COORDINATE_REPLAY_20261124.md`; it cannot be promoted as a
passing test of this corollary. Neither choice removes the requirement to
disclose the related second-stage manuscript's actual status once the
authors confirm it. Model-assisted checks are not the independent reviewer
required by QT06.

As a normalization cross-check only, for `g(x)=sin(pi x)` the truncated
sum `sum_{n=-15}^{15} exp(-(n²+1)/2)/pi` gives
`0.48394145162765223`, matching the isolated-root coefficient recorded in
the original-coordinate replay. This checks the constant for that example;
it does not turn the failed finite-epsilon 5% gate into a pass or certify
quadrature accuracy.
