# QT12 parameter window: quantifier and edge-case audit

Date: 2026-11-24. Source reviewed:
`outputs/QTDS_Submission_Package/working-review-draft/parameter-window-review.tex`,
SHA-256 `db2106ab4981913034038277d6f26ff7ff904f6e7e4856e9492c885cbc9f8c27`.
This is a model-assisted adversarial check, not independent human review or
formal verification. The global-selection and normal-coordinate theorems
are used as stated; this note does not independently re-prove them.

## Conclusion and one essential scope restriction

No counterexample or missing quantifier was found for the stated theorem,
conditional on the two cited predecessor theorems. In particular, the
initial likelihood and dynamics both use the same moving parameter, the
random initial law is on the whole plane, and the scalar and fibre bounds
are uniform in arbitrary initial `x_0`, compact scaled normal values and
compact parameter values. The deterministic calculations do not require
uniform continuity of `g` on the whole real line.

The *whole probabilistic theorem* cannot be extended merely from its
existing admissibility assumptions to arbitrary bounded continuous `g`.
For example, take `g=0` and `theta_eps=0`. The scalar likelihood has
simple zeros at both 0 and 1. The Gaussian prior gives asymptotic relative
masses `1` and `exp(-1/2)` to the respective neighborhoods, so the latter
has a positive limiting probability `exp(-1/2)/(1+exp(-1/2))`. On that
neighborhood `Y_0/eps` escapes to positive infinity; hence it is not tight
and cannot converge to the stated `H_g`. This `g` does not meet the cited
global-selection theorem's hypotheses. The present manuscript correctly
retains those hypotheses. The deterministic path estimates below are a
separate, wider statement.

## Checks

1. **Exact recursion and Euler constants.** Direct expansion confirms all
   five displayed powers of `eps` in the recursion for `u_j`, including
   `eps^3 theta u_j^2`, `eps^3 u_j^4`, and `eps^5 theta^2 u_j^2`.
   On bounded `|theta|<=M`, `|u|<=R`, the solution of
   `v'=theta v-v^3` stays in `[-K,K]` for some `K` depending on `M,R`:
   its vector field points inward at sufficiently large `|v|`. Fixing a
   larger compact set makes the recursion's defect relative to one Euler
   step of length `2 eps^2` uniformly `O(eps^3)`; standard Euler local
   error is `O(eps^4)` there. A first-exit argument plus discrete
   Gronwall over `O(eps^-2)` steps gives scalar global error `O(eps)`;
   no assertion of uniformity over unbounded `u`, unbounded `theta`, or
   unbounded time is needed. `T+1` accommodates the extra interpolation
   mesh point for small `eps`.
2. **Continuity only at the origin for deterministic fibre alignment.**
   If `g` is globally bounded and continuous at 0, write
   `G=sup|g|` and `omega_g(r)=sup_{|x|<=r}|g(x)-g(0)|`, which tends to
   zero. The scalar compact-window bound gives `|y_n|<=K eps` and
   `|x_n|<=KG eps` for every `n>=1`, independent of `x_0`. Therefore for
   `n>=2`, the displayed identity bounds the alignment error by
   `K omega_g(KG eps)+C eps`, uniformly on the asserted compact data
   sets and all `x_0`. Thus a globally uniform modulus of continuity,
   a derivative of `g`, or tightness of `x_0/eps` is not needed. For
   general merely continuous `g`, the term `omega_g(KG eps)` need not be
   `O(eps)`; the proof only asserts convergence for the vector path and
   does not claim a linear fibre error rate. For the theorem's actual
   `C^3` profiles, a local Lipschitz rate is available if desired.
3. **Even/odd indexing.** The even path starts at iterate 2 and the odd
   path at iterate 3, so both have passed the two-step fibre burn-in even
   at `t=0`. The scalar identities imply `y_{2j}/eps` approaches
   `Phi_{2j eps^2}^theta(u)` and `y_{2j+1}/eps` approaches its negative.
   Incrementing `j` only shifts macroscopic time by `2 eps^2`; ODE time
   derivatives are uniformly bounded on compact data, so this and linear
   interpolation give the indicated signed paths uniformly. Taking just
   one fibre step would generally leave a dependence on unrestricted
   `g(x_0)`, so the burn-in is meaningful.
4. **Moving likelihood over the entire plane.** For any intermediate
   `a` between 0 and `lambda`, the derivative bound
   `|z| exp(-z^2/2) <= C exp(-z^2/4)` yields the displayed mean-value
   estimate, pointwise in all `y`. Near 0 the `|y|`-weighted integral is
   actually `O(eps^2)`; near 1 the shifted root lies within `M eps^2` and
   the corresponding integral is `O_M(eps)`. Outside fixed disjoint
   neighborhoods of 0 and 1, `|p_a(y)|` is bounded away from 0 uniformly
   for sufficiently small `eps`, and the Gaussian prior integrates the
   exponentially small bound. Dropping `exp(-y^2 g(x)^2/(2eps^2))<=1`
   and integrating the `x` prior therefore give finite-measure variation
   `||Q_eps,lambda-Q_eps,0||_var=O_M(eps^2)` globally, without assuming
   the initial law is already concentrated in the basin or the selected
   branch. Since `Z_eps,0/eps -> A_g>0`, normalization gives variation
   distance `O_M(eps)` and the same bound for scaled-coordinate
   pushforwards. Constants and sufficiently-small thresholds may depend on
   the fixed profile `g` through `A_g`.
5. **Varying theta and final probabilistic step.** The sequence
   `theta_eps -> theta` need not have an `O(eps)` convergence rate.
   The deterministic error is compared first to the flow with the *same*
   `theta_eps`, and continuous dependence then gives convergence to the
   `theta` flow uniformly on compact input sets, with no quantitative rate
   asserted for that last step. Tightness of `(X_0,Y_0/eps)` comes from the
   cited normal-coordinate law and the full-plane variation bound; compact
   truncation plus deterministic path convergence yields the joint law.
6. **Closed-form flow.** For negative `theta`, the ratio
   `(exp(2 theta t)-1)/theta` is nonnegative; for positive `theta` it is
   also nonnegative. Thus the denominator is positive for all `t>=0`.
   Its limit as `theta->0` gives the separate `theta=0` expression.
   These formulas make no infinite-time or perturbed global-basin claim.
