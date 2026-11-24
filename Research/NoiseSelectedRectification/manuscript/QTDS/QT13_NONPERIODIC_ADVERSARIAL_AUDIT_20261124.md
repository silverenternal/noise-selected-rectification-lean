# QT13 nonperiodic conditional root law: adversarial audit

2026-11-24. Model-assisted audit of
`QT13_NONPERIODIC_EXTENSION_AND_SCOPE_20261124.md` against the current
`working-review-draft/main.tex`, SHA-256
`462f9bd6674b697b9ce0fbfd92836edf8c621cff187196eb32733a9b868b1286`.
No counterexample or incorrect constant was found in the candidate under
the stated assumptions. This is not independent human review, formal
verification, an external novelty search, or approval for inclusion.

## Assumptions and physical event

The manuscript introduces a real-valued `C^3` profile with nonempty,
`d`-separated root set, a shared coercivity radius `rho<d/4`, `rho<=1/4`,
and `|g(z+u)|>=c|u|` for `|u|<=rho`. Its theorem uses the literal open
cells `I_z=(z-rho,z+rho)×(1-rho,1+rho)` and their union. These are exactly
the candidate's cells, rather than periodic catalogues, selected chart cells,
or an entire `y=1` band. The boundary of any cell is posterior-null, but
that does not permit switching to a differently sized band or an atlas union.
The manuscript's `lem:geometry` states both disjointness and
`sum_z exp(-z²/4)<infinity`.

Differentiability at each `z` and the shared lower bound give
`|g'(z)|>=c`, including negative derivatives. Thus each local residual
Jacobian is nonsingular and `B=sum_z exp(-(z²+1)/2)/|g'(z)|` is positive
and finite. No global bound on `g'`, profile periodicity, or global bound on
`g` is used in the candidate's root-box argument. The main theorem's
exterior gap *is* used through its full-plane normalizer asymptotic when
converting the root-union numerator to full posterior probability; it is
not needed for the conditional quotient alone.

## Direct constants and countable domination

Under `x=z+epsilon*v`, `y=1+epsilon*w`, the prior is
`(2pi)^(-1) exp(-((z+epsilon*v)^2+(1+epsilon*w)^2)/2)`, the area Jacobian
is `epsilon²`, and the scaled residual tends pointwise to
`(g'(z)*v,w)`. On every transformed box, the residual exponential is
bounded by `exp[-(9/32)(c²v²+w²)]`. Multiplying by
`(2pi)^(-1) exp(-((|z|-rho)_+)²/2)` dominates the prior-likelihood
integrand divided by `epsilon²`; the transformed-cell indicator must be
included and set to zero outside its moving domain. Since
`((|z|-rho)_+)²/2 >= z²/4-rho²/2`, the root weights are dominated by
`exp(rho²/2) exp(-z²/4)` and are summable.

The Gaussian majorant integrates to `16/(9c)` including the prior factor
`1/(2pi)`. The limiting linear transform has **absolute** Jacobian
`|g'(z)|`: its inverse factor combines with the prior evaluated at `(z,1)`
to yield the stated `b_z`, and the transformed residual is standard
bivariate normal. Taking the constant test gives root-union numerator
`epsilon² B+o(epsilon²)`; normalizing by the root-union mass proves the
independent joint label/image limit. Using the manuscript's
`Z_{g,epsilon}/epsilon -> A_g=E[(1+g(X)^2)^(-1/2)]>0` then gives
`mu_{g,epsilon}(I)=epsilon B/A_g+o(epsilon)`. Once the conditional
denominator is at least `B/2` after scaling, the same majorant supplies the
stated explicit outside-finite-label bound with constant
`32 exp(rho²/2)/(9cB)`.

**Do not turn this into a two-term expansion of the full evidence.** The
candidate establishes the exact *root-box contribution* and a first-order
posterior allocation; the main theorem only supplies
`Z_{g,epsilon}=epsilon A_g+o(epsilon)`. To assert
`Z_{g,epsilon}=epsilon A_g+epsilon² B+o(epsilon²)`, one must separately
control the order-`epsilon²` sheet correction and the entire physical
complement. The periodic second-stage work contains additional arguments
for a more specialized class; its conclusion must not be transferred to the
nonperiodic class without checking those hypotheses and remainders.

## Dynamics and old-result overlap

For `a*epsilon<1-rho`, every initial point of the union has `|Y_0|>a*epsilon`,
so `T=0` is impossible. Thereafter `T=1` is *exactly* the event that the
second coordinate of `F_g(X_0,Y_0)/epsilon` lies in `[-a,a]`. The joint
limit and the Gaussian-null boundary give the stated fixed-label and
marginal limits. The scalar basin `(-1,2)` contains every box's base
coordinate and yields finite entry into every positive-radius base target,
independently of `g`'s global bound. This does not transfer a planar path
limit to an unbounded `g`; such a conclusion must retain its own hypotheses.
The finite-noise time-zero probability is zero even though an
`epsilon²`-rescaled entrance law could acquire a zero atom from later steps;
weak convergence alone never establishes convergence of an atom.

The current manuscript's `lem:root-cells` gives a Gaussian-weighted upper
bound and the global selection theorem gives only `O(epsilon)` for union
probability. Its full-posterior unconditioned normal-coordinate law cannot
be conditioned on an event whose probability vanishes by applying weak
convergence alone. The older periodic second-stage
`profile_class_core.tex`, Corollary `cor:profile-class-conditional-root-law`,
already proves the physical conditional atomic law and root-label `ell^1`
convergence, and its earlier two-term results already supply the periodic
rare-allocation coefficient. Its weighted scaled-cell proof is closely
related. The inspected statement does not itself state the joint law of the
label with the scaled *first image*, nor the `T=1` dynamical event. The
candidate's general nonperiodic, conditional residual and one-step assertions
are therefore a mathematical extension of inspected project statements,
not an assertion of literature-wide priority or of independence from their
proof techniques. Any related-manuscript disclosure remains author-dependent.

## Limits of this audit

The proof in the candidate is a direct dominated-convergence calculation,
not a new global two-term evidence theorem. This check has not examined all
Lean modules for an equivalent indirect result and does not change the
frozen companion's stated coverage. If included in the working manuscript,
the exact new text, its scope and all dependent references require fresh
human mathematical review and versioned build verification.
