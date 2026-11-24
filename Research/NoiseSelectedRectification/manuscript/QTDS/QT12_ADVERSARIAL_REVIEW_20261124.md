# QT12 parameter–noise theorem: adversarial review

Snapshot: `working-review-draft/parameter-window-review.tex`, SHA-256
`db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27`,
and `main.tex`, SHA-256
`2762563fead26a58dfc42de08fdf45c63578a7c9719733258ec97a6b963a581e`.
This is a new model-assisted adversarial review of the stated theorem and
proof. It is not independent human review, a source-priority determination,
or verification of the predecessor's proof.

## Result and scope

No counterexample or substantive gap was found in the aspects checked below
under the theorem's stated assumptions. In particular, neither the moving
likelihood's second root nor unbounded initial tangential coordinates produces
the suspected failure. This is a bounded review: it assumes the existing
normal-coordinate theorem and its hypotheses, rather than reproving them.

## Exact algebra and clock

For `p_lambda(y)=y(y-1-lambda)` and `lambda=theta*eps^2`, exact symbolic
expansion of `p_lambda(p_lambda(eps*u))/eps` minus the displayed recurrence
is zero. The dominant term per two iterates is
`2 eps^2 (theta*u-u^3)`, and the mesh spacing is `2 eps^2`; thus the
limit ODE has vector field `theta*u-u^3`, including for negative theta.
For every fixed finite `M,R,T`, its solution from `[-R,R]` remains in
`[-max(R,sqrt(M+1)),max(R,sqrt(M+1))]`: the vector field points inward
outside this interval for all `|theta|<=M`. On a larger bounded interval,
its derivative is uniformly Lipschitz. The difference between one step of
the exact recursion and Euler is `O(eps^3)` uniformly there, while the ODE
one-step remainder is `O(eps^4)`. Up to `O(eps^-2)` steps, a standard
stopped discrete Gronwall argument yields `O(eps)`; choosing the larger
interval with a fixed positive buffer closes the stopping argument. The
positive denominator in the stated closed-form solution is valid for both
signs of theta, and the theta-zero formula follows by continuity.

As a non-proof diagnostic, I directly iterated the exact scalar map for
`theta in {-2,0,2}`, `u in {-1.5,-0.3,0,0.3,1.5}`, and mesh times through
`T=1`. The largest absolute discrepancy from the ODE solution was
`0.0808679, 0.0398891, 0.0198181, 0.00987782` for
`eps=0.08,0.04,0.02,0.01` respectively. This finite grid is consistent with
the displayed bound but does not establish it.

## Fibre burn-in and random initial condition

The first fibre iterate is `x_1=eps*u*g(x_0)`, so globally bounded `g`
controls it uniformly for *all* `x_0`. The first scaled fibre value need
not yet approach `-g(0)u`: it still contains `g(x_0)`. At the second
iterate `x_1=O(eps)` makes continuity at zero available, and the exact
identity
`(x_n+g(0)y_n)/eps = (y_(n-1)/eps)(g(x_(n-1))-g(0)) + g(0)(y_(n-1)+y_n)/eps`
is valid for `n>=2`, without division by `y_n`. The second term is
`O(eps)` and the first is `o(1)` uniformly on the stated compact normal
and parameter sets; no unproved Lipschitz rate for `g` is needed. The
`2j+2` / `2j+3` indexing avoids the first-iterate problem, and an extra
mesh point provides endpoint interpolation.

The deterministic compact-uniform bounds allow any tight normal initial
sequence, not a common coupling or independence of `X_0` and `U_eps`.
Joint convergence of `(X_0,U_eps)` to `(S,U)` and the continuity of the
limiting map into path space give the stated joint law by an extended
continuous-mapping argument and compact truncation. For varying
`theta_eps`, convergence `theta_eps -> theta` is essential: bounded but
oscillating parameters alone do not select a single parameter-dependent
path law. The theorem correctly assumes convergence.

## Moving likelihood and noncompact tails

For fixed `M`, the derivative inequality in the proof is uniform in
`|lambda|<=M eps^2`; no derivative of `g` enters. Splitting the remaining
one-dimensional Gaussian-prior integral into fixed neighborhoods of `0`
and `1` and their complement yields the displayed `O_M(eps)` bound even
after taking the supremum over moving roots `1+a`: near `0`, the other
factor stays bounded away from zero; near `1`,
`|y-1-a| >= (|y-1|-M eps^2)_+`; away from both, the scalar residual has
a uniform positive lower bound. The additional factor `|y|` is harmless
under the Gaussian prior. Thus the full-plane finite-measure difference
has variation norm `O_M(eps^2)`. The predecessor gives
`Z_(eps,0)/eps -> A_g>0`; the resulting `O_M(eps)` normalized
total-variation comparison and the positive lower bound for the moving
normalizer are valid. In particular, there is no need to identify the
moving height-one branch with its unperturbed counterpart or condition on
the old basin. The special map with `g=0` on a positive-Gaussian-mass set
does not contradict this argument, but it is outside the theorem's
predecessor hypotheses and would require a different initial normal-law
analysis.

## Deliberately retained boundaries

- All statements concern a fixed bounded admissible `g`, fixed finite `T`,
  and a convergent `theta_eps`; they do not assert infinite-time convergence,
  a parameter-uniform global basin, or uniformity over arbitrary profiles.
- The same `lambda_eps` occurs in both the initial likelihood and the
  iterated map. The proof's total-variation estimate uses this exact
  likelihood comparison; it does not prove arbitrary data perturbations.
- The known identical scalar-map and flip-scaling antecedents are a
  separate source-comparison issue. This check cannot establish novelty.
