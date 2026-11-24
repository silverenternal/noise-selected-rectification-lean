# R2 noncompact phase: robust Gaussian-tail extension

Status: **finite-tail scalar theorem complete and independently audited;
priority unverified.** The critical and supercritical transformed-density,
normalizer, transition/tail, and total-variation arguments are respectively
audited in `R2_FINITE_TAIL_CRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md` and
`R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`. This is an
exactly integrated scalar Gaussian product theorem, not an NSR-S result or a
novelty, priority, or publication claim. No Lean formalization of the
analytic assertions is made. The common-hypothesis three-phase assembly is
checked in `R2_FINITE_TAIL_PHASE_ASSEMBLY_AUDIT_20260914.md`.

## Model and hypotheses

Let `(X,Y)` be independent standard Gaussians, let `beta>0`, and let
`q : R -> R` be Borel and locally bounded.  Suppose that the two finite tail
limits

```text
q(x) -> q_+  as x -> +infinity,
q(x) -> q_-  as x -> -infinity                                      (H)
```

exist.  Put

```text
a(x) = exp(-beta x^2 + q(x)),
F(x,y) = a(x)y,
Z(epsilon) = E exp(-F(X,Y)^2/(2 epsilon^2)),
L = log(1/epsilon).
```

Thus `log a(x)=-beta x^2+q_+ + o(1)` at the positive Gaussian tail and
analogously with `q_-` at the negative tail.  Exact integration in the normal
coordinate gives

```text
Z(epsilon) = integral_R phi(x) h_epsilon(x) dx,
h_epsilon(x) = [1 + exp(2L-2 beta x^2+2q(x))]^(-1/2),
phi(x) = (2 pi)^(-1/2) exp(-x^2/2).                              (1)
```

For `c in R`, define

```text
w_(beta,c)(u) = exp(-u/2) / sqrt(1+exp(-2 beta u+2c)),
I_(beta;q_-,q_+) = integral_R [w_(beta,q_-)(u)+w_(beta,q_+)(u)] du.
```

When `beta>1/2`, this integral is finite and positive.  It reduces to twice
the integral in the literal `q=0` calculation.

## Candidate theorem pending proof completion

Under (H), as `epsilon -> 0+`:

```text
0 < beta < 1/2:
  Z(epsilon)/epsilon -> C_<,
  C_< = integral_R phi(x) exp(beta x^2-q(x)) dx.

beta = 1/2:
  Z(epsilon)/(epsilon sqrt(L))
    -> [exp(-q_-)+exp(-q_+)]/sqrt(pi).

beta > 1/2:
  Z(epsilon) sqrt(L)/epsilon^(1/(2 beta))
    -> sqrt(beta)/(2 sqrt(2 pi)) I_(beta;q_-,q_+).                (2)
```

The constant `C_<` is finite because (H) bounds `q` below outside a compact
set and `beta<1/2`.  For the literal model `q_-=q_+=0`, (2) recovers exactly
the three constants already recorded in the project.

The normalized `X` marginal also has a total-variation phase diagram.

```text
0 < beta < 1/2:
  X converges in TV to the density
    phi(x) exp(beta x^2-q(x))/C_<.

beta = 1/2:
  X/sqrt(2L) converges in TV to the density
    exp(-q_-)/S on (-1,0),  exp(-q_+)/S on (0,1),  and 0 otherwise,
  where S=exp(-q_-)+exp(-q_+).

beta > 1/2:
  (sgn X, X^2-L/beta) converges in TV on {-,+} x R to the density
    w_(beta,q_s)(u)/I_(beta;q_-,q_+)
  with respect to counting measure in `s` and Lebesgue measure in `u`.
```

The supercritical conclusion retains the complete limiting sign imbalance.
The fair independent sign in the literal model is a consequence only of its
even coefficient; it is not robust under unequal tail constants.

The remaining one-sign integral has the explicit evaluation

```text
integral_R w_(beta,c)(u) du
 = B((2 beta-1)/(4 beta),1/(4 beta)) exp(-c/(2 beta))/(2 beta).
```

Thus the limiting sign mass is proportional to `exp(-q_s/(2 beta))`; the
conventional proof and its audit status are recorded separately in
`R2_FINITE_TAIL_SUPERCRITICAL_CONSTANT_EVALUATION_20260914.md`.

At the same escaping scale, the candidate joint normal coordinate
`a(X)Y/epsilon` has an explicit limiting joint density with `(sgn X,U)`;
the exact transformed-density/Scheffe proof candidate is
`R2_FINITE_TAIL_SUPERCRITICAL_JOINT_TV_REPAIR_20260914.md`. It is not part of
the completed marginal theorem until independently audited.

## Proof audit

### Subcritical phase

From (1),

```text
h_epsilon(x)/epsilon
 = exp(beta x^2-q(x)) /
   sqrt(1+epsilon^2 exp(2 beta x^2-2q(x))).
```

This converges pointwise to `exp(beta x^2-q(x))` and is bounded by it.
The latter times `phi` is integrable: outside a compact set (H) supplies a
uniform lower bound for `q`, and the remaining Gaussian exponent is
`-(1/2-beta)x^2`.  Dominated convergence proves the evidence limit.  The
normalized marginal densities converge pointwise to the displayed probability
density, so Scheffe's lemma gives TV convergence.

### Critical phase

Fix `delta>0`.  By (H), outside a fixed compact set, `q` lies within
`delta` of `q_+` or `q_-` on the respective half-lines.  In the coordinates
`x=sqrt(2L)z`, the contribution of every compact `x`-set is `O(epsilon)` and
therefore vanishes after division by `epsilon sqrt(L)`.  On a fixed compact
subinterval of `(0,1)`, respectively `(-1,0)`, formula (1), after extracting
the tube factor, converges uniformly to the constant `exp(-q_+)`, respectively
`exp(-q_-)`, times `epsilon/sqrt(2 pi)`.  The parts with
`|z|>1+eta` are controlled by the Gaussian tail form of (1), uniformly after
normalization.  The two boundary strips have length `O(eta)` and a uniform
`O(epsilon sqrt(L))` integral bound obtained by splitting at
`|x|=sqrt(2L)(1+eta)`.

First let `L` tend to infinity, then `eta` and `delta` tend to zero. This
gives the middle evidence line of (2). The asserted critical TV conclusion
requires an additional displayed transformed normalized density and mass
control before Scheffe's lemma; this proof-completion task remains open.

### Supercritical phase

Set `a_L=L/beta`, `T=X^2`, and `U=T-a_L`.  Before normalization, the joint
density of `(sgn X,U)` is, up to the common positive factor,

```text
1_{u>-a_L} exp(-u/2) (1+u/a_L)^(-1/2)
 / sqrt(1+exp(-2 beta u+2q(s sqrt(a_L+u))).                   (3)
```

Here `s` is `+` or `-`.  At every fixed `(s,u)`, (H) turns (3) into
`w_(beta,q_s)(u)`.  The same three-region argument used for the literal
model applies after enlarging its constants: (H) makes `q` uniformly bounded
outside a compact set, so the left tail is bounded by a multiple of
`exp((beta-1/2)u)` and the right tail by a multiple of `exp(-u/2)`.
The fixed compact region converges uniformly.  The moving endpoint region
is controlled by the integrable left-tail estimate together with the
`(1+u/a_L)^(-1/2)` factor, exactly as in the literal calculation.  Hence the
normalizers converge to `I_(beta;q_-,q_+)` and the evidence prefactor from
the `t=x^2` substitution is

```text
sqrt(beta)/(2 sqrt(2 pi)).
```

This proves the proposed third evidence limit. The separate repair and
independent audit below complete the supercritical TV statement.

## Supercritical TV repair disposition (2026-09-14)

`R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md` supplies the omitted
exact pushed-forward density, normalizer convergence, moving-endpoint bound,
and Scheffe step. `R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md`
independently checks that proof, so the finite-tail supercritical marginal-TV
claim is passed at its stated scope. This does not extend the result beyond
finite tail limits or change any priority, novelty, or NSR-S status.

## Why a weaker logarithmic tail hypothesis fails

The condition `q(x)=o(x^2)` alone preserves the leading quadratic exponent
but does **not** preserve the phase diagram.  At the critical value
`beta=1/2`, take

```text
q(x)=log(1+x^2),
a(x)=exp(-x^2/2)(1+x^2).
```

It has `q(x)=o(x^2)`, but direct dominated convergence yields

```text
Z(epsilon)/epsilon
 -> integral_R phi(x) exp(x^2/2)/(1+x^2) dx
 = sqrt(pi/2).
```

Indeed the prelimit integrand after division by `epsilon` is bounded by the
integrable displayed limit integrand.  Thus the literal critical
`epsilon sqrt(log(1/epsilon))` scale is absent. Some condition stronger than
`q=o(x^2)` is needed for the particular finite-tail conclusion proposed here;
(H) is a sufficient candidate hypothesis, not a necessary condition proved
by this example.

## Scope boundary

This is an exactly integrated two-dimensional Gaussian model with a scalar
linear normal coordinate.  It supplies no general nonproper coarea theorem,
no claim about arbitrary perturbations, no NSR-S conclusion, and no novelty
or literature-priority claim.  Any manuscript use remains subject to the
primary-source gate in `R2_NONCOMPACT_BETA_PHASE_PRIMARY_AUDIT_20260914.md`.
