# R2 beta-log-tail exact-family adversarial proof audit

Status: **analytic claims pass on the displayed exact family; the minor
fixed-window and traceability corrections are applied.**

Scope: this is an independent check of
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md` and the theorem statements in
`R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`.  It checks only the explicit
Gaussian product family.  It does not assess priority, general-tail
stability, a joint `(X,Y)` posterior limit, or publication readiness.

## Exact reduction and normalizations: passed

With standard-normal `X,Y`, conditioning on `X=x` gives

```text
E_Y exp(-a_alpha(x)^2 Y^2/(2 epsilon^2))
  = (1 + epsilon^(-2)e^(-x^2)(1+x^2)^(2 alpha))^(-1/2).
```

Multiplying by the `X` density and extracting
`epsilon exp(x^2/2)(1+x^2)^(-alpha)` from the reciprocal square root yields

```text
Z_alpha(epsilon)
 = epsilon/sqrt(2 pi) integral_R
     (1+x^2)^(-alpha) D_L(x^2) dx.
```

The two branches `x=+-sqrt(t)` give

```text
integral_R (1+x^2)^(-alpha)D_L(x^2)dx
 = integral_0^infinity t^(-1/2)(1+t)^(-alpha)D_L(t)dt.
```

Thus the stated `Z=epsilon K_L/sqrt(2 pi)` has no missing factor of two.
The same evenness proves that `sgn(X)` is a fair independent sign conditional
on `T=X^2`; the claimed `T` density is normalized by the same `K_L`.

## `alpha > 1/2`: passed

`D_L(t)` lies in `[0,1]` and tends pointwise to one as `L` tends to infinity.
Here `f_alpha(t)=t^(-1/2)(1+t)^(-alpha)` is integrable precisely when
`alpha>1/2`.  Dominated convergence therefore gives the beta integral and
the evidence constant.  The normalized tilted `X` densities converge a.e.
to `(1+x^2)^(-alpha)/B(1/2,alpha-1/2)`; both are densities.  Scheffe's lemma
therefore proves TV convergence on the `X` marginal.  The stated topology is
valid and is not being used to assert a joint `(X,Y)` limit.

## `alpha < 1/2`: passed

For fixed `alpha<1/2`, the proposed derivative lower bound is valid:

```text
S_L'(t)=1-2 alpha/(1+t) >= min(1,1-2 alpha)>0.
```

Since `S_L(0)=-2L` and `S_L(t)` tends to infinity, this also proves the
existence and uniqueness of the positive cutoff.  The inner loss, relative
strip, and outer tail estimates in (D), (F), and (G) have the correct signs
and normalizing power `T_L^kappa`.  In particular, (E) follows after
`t=T_L v`, because

```text
T_L^(1-kappa) f_alpha(T_L v) -> v^(kappa-1),
kappa = 1/2-alpha,
```

and the origin singularity is integrable for every `kappa>0`.  Taking the
inner lower bound first and the strip/outer upper bound second proves
`K_L/T_L^kappa -> 1/kappa`.

The rescaled density `p_L(v)` is exactly normalized.  For each `v>0` with
`v != 1`, the identity for `S_L(T_L v)` forces the displayed cutoff limit;
the resulting density is `kappa v^(kappa-1) 1_(0,1)(v)`.  Since this and
every `p_L` integrate to one, Scheffe applies directly.  The signed
square-root transformation has density `|y|p_L(y^2)`, including its factor
from the two inverse branches, so its second Scheffe invocation is valid.

## `alpha = 1/2`: passed, with a harmless constant correction

The logarithmic substitution is exact:

```text
t=e^u-1,  dt=e^u du,
t^(-1/2)(1+t)^(-1/2)dt=(1-e^(-u))^(-1/2)du,
S_L(t)=g(u)-g(A).
```

Also `h-1` is integrable at both zero and infinity.  The bounds in (N) are
sufficient: on `[1,T]`, `q(T)-q(t)>=(T-t)/2`; on `[T,infinity)`,
`q(t)-q(T)>=(t-T)/2`; together with the soft-cutoff inequalities these give
both losses as `O(1)` (indeed smaller).  Hence `K_L=A+O(1)`.

The pushforward density

```text
q_L(r)=A h(Ar) D(g(Ar)-g(A))/K_L
```

is exact, integrates to one on `(0,infinity)`, and converges a.e. to
`1_(0,1)`.  Scheffe therefore supplies the claimed TV convergence of `R_L`.
Exact fair-sign independence then supplies TV convergence of the
sign--`R_L` product law.

There is one literal constant error in the explanatory sentence at
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md:224-226`: for arbitrary fixed
`M>0`, the mass of `[T-M,T+M]` need not be **at most** `2M/T` for all large
`T`.  Its correct bound is `O(M/T)` (or `2M/T+O_M(T^(-2))`), which proves the
following normalized `O(M/(TA))` conclusion unchanged.  This is an
exposition-level correction, not a gap in the evidence or TV proof.

## Candidate-file traceability correction

The retained proof now explicitly points to the completed relative-strip,
transition-density, and Scheffe steps in
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`, and its heading no longer calls
the exact classification a candidate. The earlier stale wording was accurate
before the repair but no longer describes the current file. This correction
does not enlarge the theorem's scope.

## Audit disposition

No normalization, regime, dominated-convergence, Scheffe, or claimed
marginal-TV error was found in the exact-family theorem once the repair note
is read as its proof. The fixed-window statement now uses `O(M/T)`, and the
candidate-file wording has been reconciled. Neither correction supports a
priority or novelty claim.
