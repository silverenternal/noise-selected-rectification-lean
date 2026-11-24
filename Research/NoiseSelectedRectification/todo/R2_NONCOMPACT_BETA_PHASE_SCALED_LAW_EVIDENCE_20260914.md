# R2 noncompact beta phase: normalized marginal laws

Status: **proved for the literal scalar Gaussian model below.**  This is an
analytic companion to `R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`.  It
does not assert a general nonproper theorem, a joint posterior limit, a
priority result, or publication novelty.

## Object and exact marginal

Let `P_epsilon` be the probability measure on `(X,Y)` obtained from two
independent standard normals by reweighting with

```text
exp(-exp(-2 beta X^2) Y^2/(2 epsilon^2)),       beta > 0.
```

Write `Q_epsilon` for its `X` marginal, `L=log(1/epsilon)`, and
`phi(x)=(2 pi)^(-1/2) exp(-x^2/2)`.  Gaussian integration in `Y` gives the
following exact density of `Q_epsilon`:

```text
p_epsilon(x) = phi(x) h_epsilon(x) / Z_beta(epsilon),
h_epsilon(x) = [1 + exp(2L-2 beta x^2)]^(-1/2).             (1)
```

The evidence asymptotics used below were proved independently in
`R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`.

All total-variation claims below use
`d_TV(mu,nu)=sup_A |mu(A)-nu(A)|`, one half of the `L1` distance for densities.
They follow from the elementary Scheffe lemma: pointwise convergence of
probability densities to a probability density implies `L1`, hence TV,
convergence.  This invocation is legitimate here because every displayed
prelimit expression is an exactly normalized density.

## Theorem

As `epsilon -> 0+` (equivalently `L -> infinity`), the `X` marginal has the
following phase diagram.

```text
0 < beta < 1/2:
  Q_epsilon -> N(0, (1-2 beta)^(-1)) in total variation.

beta = 1/2:
  Law_{Q_epsilon}(X/sqrt(2L)) -> Uniform[-1,1]
  in total variation.

beta > 1/2:
  Law_{Q_epsilon}(X^2-L/beta) -> nu_beta in total variation,
```

where `nu_beta` has density

```text
g_beta(u) = exp(-u/2)
  / ( I_beta sqrt(1+exp(-2 beta u)) ),                 u in R,

I_beta = integral_R exp(-u/2)/sqrt(1+exp(-2 beta u)) du
       = B((2 beta-1)/(4 beta),1/(4 beta))/(2 beta).
```

The sign of `X` is, for every epsilon, an independent fair sign conditional
on `X^2`; thus the supercritical statement also identifies the two escaping
packets.  Equivalently, with `a=L/beta`,

```text
Law_{Q_epsilon}(2 sqrt(a) (|X|-sqrt(a))) -> nu_beta
```

in total variation.  This latter form records the radial fluctuation at the
escaping radius.  Consequently `|X|/sqrt(L/beta) -> 1` in probability for
`beta>1/2`; the limiting law is nontrivial only after the displayed centering.

## Proof: subcritical phase

From (1),

```text
h_epsilon(x) = epsilon exp(beta x^2)
  / sqrt(1+epsilon^2 exp(2 beta x^2)).
```

The evidence result says
`Z_beta(epsilon)/epsilon -> (1-2 beta)^(-1/2)`.  Hence the density in (1)
converges pointwise to

```text
sqrt(1-2 beta) phi(x) exp(beta x^2)
= sqrt((1-2 beta)/(2 pi)) exp(-(1-2 beta)x^2/2),
```

the density of the stated normal law.  It is a probability density, so
Scheffe's lemma proves the TV statement.  Notice that this is stronger than
the dominated-convergence argument for evidence alone.

## Proof: critical phase

Set `beta=1/2` and `z=x/sqrt(2L)`.  The exact density of `z` is

```text
r_L(z) = A_L / sqrt(1+exp(-2L(1-z^2))),
A_L = sqrt(L/pi) exp(-L)/Z_(1/2)(epsilon).                 (2)
```

The critical evidence law yields `A_L -> 1/2`.  Away from `z=1,-1`, the
second factor in (2) tends to `1` when `|z|<1` and to `0` when `|z|>1`.
Therefore `r_L(z)` converges almost everywhere to
`(1/2) 1_{[-1,1]}(z)`.  Both sides are probability densities, and Scheffe's
lemma gives TV convergence.  In particular, the critical mass is spread over
the entire interval of radii up to `sqrt(2L)`: it is not concentrated in an
`O(1)` window around its outer edge.

## Proof: supercritical phase

Let `beta>1/2`, `a=L/beta`, and use `t=x^2`.  Symmetry in (1) gives the
exact density of `T=X^2` on `(0,infinity)`:

```text
f_epsilon(t) = [sqrt(2 pi) Z_beta(epsilon)]^(-1)
  t^(-1/2) exp(-t/2) / sqrt(1+exp(2L-2 beta t)).            (3)
```

For `U=T-a`, cancel the common constants in (3).  Its normalized density is

```text
q_L(u) = 1_{u>-a} w_beta(u)(1+u/a)^(-1/2) / J_L,
w_beta(u) = exp(-u/2)/sqrt(1+exp(-2 beta u)),
J_L = integral_(-a)^infinity w_beta(v)(1+v/a)^(-1/2) dv.  (4)
```

The supercritical evidence proof already establishes, by the same three
region estimate at the moving left endpoint,

```text
J_L -> I_beta = integral_R w_beta(v) dv < infinity.
```

For completeness, integrability follows from
`w_beta(u)=O(exp((beta-1/2)u))` as `u -> -infinity` and
`w_beta(u)=O(exp(-u/2))` as `u -> infinity`.  For every fixed `u`, (4)
therefore converges to `g_beta(u)=w_beta(u)/I_beta`.  Since `q_L` and
`g_beta` are probability densities, Scheffe's lemma proves

```text
d_TV(Law(U),nu_beta) -> 0.                                (5)
```

This proves the centered-square assertion.  The beta-integral expression
for `I_beta` follows by `q=exp(2 beta u)`, exactly as in the evidence proof.

For the radial version, put

```text
R_L=2 sqrt(a)(sqrt(T)-sqrt(a)).
```

The map from `u=U` to `r=R_L` is a bijection from `(-a,infinity)` onto
`(-2a,infinity)`, with inverse `u=r+r^2/(4a)` and derivative
`du/dr=1+r/(2a)`.  Thus its exact density is

```text
1_{r>-2a} q_L(r+r^2/(4a)) (1+r/(2a)).                     (6)
```

For each fixed `r`, (6) tends to `g_beta(r)`.  It is again a probability
density, hence a second application of Scheffe proves TV convergence of
`R_L` to `nu_beta`.  Tightness in (5) immediately gives
`R_L/sqrt(a) -> 0` in probability, which is equivalent to
`|X|/sqrt(a) -> 1` in probability.

Finally, because (1) is even, conditional on `X^2=t>0` the two values
`sqrt(t)` and `-sqrt(t)` have equal mass.  The sign is therefore a fair sign
independent of `T`, proving the packet assertion.

## Scope boundary

This calculation concerns only the explicit Gaussian product model and the
`X` marginal formed after exact integration in `Y`.  It does not establish a
normalized joint `(X,Y)` limit, robustness under perturbation of the normal
scale or prior, a general escaping-minimum theorem, a theorem about NSR-S, or
literature priority.  The primary-source gate in
`R2_NONCOMPACT_BETA_PHASE_PRIMARY_AUDIT_20260914.md` remains mandatory before
any novelty or manuscript claim.
