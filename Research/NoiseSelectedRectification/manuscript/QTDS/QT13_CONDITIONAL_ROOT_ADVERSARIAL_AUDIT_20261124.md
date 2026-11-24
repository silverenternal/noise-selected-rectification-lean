# QT13 conditional root-image candidate: adversarial audit

Date: 2026-11-24. Reviewed `QT13_CONDITIONAL_ROOT_DYNAMICS_20261124.md`
(SHA-256 `3e46ff79519394104fd9ca25eb131f85e3e87e54f0fd1c966f8dad0f3da47871`),
`second_stage_periodic/profile_class_core.tex` (SHA-256
`39253d8f82ee551c60d5a2d58255a136f941743ceee74b7653a795e3badff94c`),
and the current working manuscript's cited scalar crossover and shrinking
entrance proofs. This is model-assisted scrutiny, not independent human
review, a Lean proof, or an external novelty assessment. The candidate is
not present in the current QTDS manuscript.

## Outcome and requirements

No counterexample was found in the stated periodic, simple-root setting.
The following details are essential to turn the candidate into a complete
proof. In particular, the radius is the radius *constructed in the cited
periodic root-box geometry*, not an arbitrary disjoint allocation supplied
without the needed uniform estimates. The scalar crossover and shrinking
entrance estimates are used as already proved; this check does not separately
re-prove the working manuscript's main theorem.

1. **Only one residual zero per box.** The cited construction chooses
   `rho < min(delta, sigma/3, 1/4)`, with common `|g(z+u)|>=c|u|` for
   `|u|<delta` and minimum root separation `sigma`. Thus each horizontal
   root interval contains exactly its specified zero and no other, even at
   its boundary; the vertical interval has `y>3/4` and excludes the entire
   sheet `y=0`. As `F_g=(y g(x),y(y-1))`, its only zero in a cell is
   `(z,1)`. Without these properties, e.g. a box containing a second root
   or meeting `y=0`, the candidate's one-root weight and Gaussian limit
   would not follow.
2. **Untruncated cell domination and all roots.** Put `x=z+epsilon v`,
   `y=1+epsilon w`, and extend each rescaled cell integrand by zero outside
   `|epsilon v|,|epsilon w|<rho`. Inside, `y>=3/4` and the coercivity imply
   `|F_g(x,y)|²/epsilon² >= (9/16)(c² v²+w²)`. The Gaussian prior satisfies
   `exp(-(z+epsilon v)²/2) <= exp(-((|z|-rho)_+)²/2)`; drop the remaining
   prior factor, which is at most 1. Therefore, for every bounded test of
   `(z,F_g/epsilon)`, the absolute rescaled cell integral is bounded by a
   constant times
   `exp(-((|z|-rho)_+)²/2) exp(-(9/32)(c² v²+w²))`.
   The Gaussian integral is finite, and the root-index weights are
   summable because the catalogue has finitely many representatives per
   period. This gives dominated convergence over the *whole* countable
   disjoint union and both unbounded rescaled coordinates, with no omitted
   boundary strip; indicator functions converge pointwise to one. No
   global diffeomorphism or global residual-coordinate substitution is
   being assumed.
3. **Jacobian and sign.** For a fixed `z`, the limit of the rescaled
   residual is `(g'(z)v,w)` and the Gaussian prior tends to
   `(2pi)^-1 exp(-(z²+1)/2)`. The linear change of variables has absolute
   Jacobian `|g'(z)|`; it produces cell mass coefficient
   `a_z=exp(-(z²+1)/2)/|g'(z)|` and the standard two-dimensional Gaussian
   expectation. A negative derivative reverses one coordinate but does not
   alter its standard-normal law or the weight. Positivity and finiteness
   of `A=sum_z a_z` follow from the nonempty periodic catalogue, derivative
   lower bound and Gaussian summability. Division yields the stated
   factorized joint law on the countable discrete label space times `R²`.
4. **Path conclusion's index and initial-state scope.** The first image
   has base coordinate `epsilon B_epsilon` with `B_epsilon=>G_2` jointly
   with the label; the first-image fibre coordinate can be arbitrary for
   the deterministic theorem because its estimate is uniform in *all*
   initial fibre values. For `N_epsilon->infinity`, the relevant time is
   `N_epsilon-1`, so its parity is the opposite of the original iterate
   and `(N_epsilon-1)epsilon²->tau`. On compact intervals of `B_epsilon`,
   the cited crossover gives the required uniform approximation; joint
   tightness supplies the truncation. A countable label is tight by the
   convergent label distribution, but need not be bounded uniformly in
   the deterministic dynamics. The `N_epsilon->infinity` assumption is
   indispensable: applying this fibre-aligned limit at the first image
   would replace the genuine independent two-dimensional Gaussian by a
   line-supported variable.
5. **First entry is not time zero.** If epsilon is small enough that
   `a epsilon < 1-rho`, every root-box draw satisfies `T_epsilon,a>=1`.
   Its first-image base coordinate lies in `(-1,2)` because
   `|y(y-1)|<rho(1+rho)<1` on each box. The scalar crossing proof applies
   to the *first-image* normal coordinate; together with joint weak
   convergence and compact truncation, this gives the candidate's
   `epsilon² T_epsilon,a => h_a(G_2)` (the extra first step contributes
   only `epsilon²`). The boundary `|G_2|=a` has probability zero.
   Separately, `T=1` is exactly the event
   `|pi(F_g(X_0,Y_0))/epsilon|<=a`; the boundary-free normal limit gives
   `Q_epsilon(T=1)->P(|G_2|<=a)`. The limit's atom at zero is a statement
   about scaled waiting times; weak convergence alone does not identify
   convergence of atom probabilities, and it does not imply a finite-noise
   time-zero event.

These checks provide a concrete weighted-test route but do not remove the
need for expert scrutiny, source-overlap disclosure, and a final editorial
choice before incorporating a new result in the manuscript.
