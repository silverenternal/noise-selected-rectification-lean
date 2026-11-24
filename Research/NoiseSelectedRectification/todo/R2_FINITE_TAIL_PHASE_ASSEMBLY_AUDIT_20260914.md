# R2 finite-tail three-phase assembly audit

Status: **passed scalar-theorem assembly audit.** This checks that the three
finite-tail phase statements in
`R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` share one model and one
hypothesis set, and that their separately audited proof atoms compose. It
does not establish a general noncompact theorem, priority, originality, or
submission readiness.

## Common statement boundary

In every branch, `X,Y` are independent standard normals,

```text
a(x) = exp(-beta x^2+q(x)),
F(x,y) = a(x)y,
epsilon=exp(-L),
```

where `beta>0`, and Borel locally bounded `q` has finite limits `q_-` and
`q_+` at the two infinities. These hypotheses give one global bound on `q`.
Exact integration in `Y` gives the common tilted `X` density

```text
phi(x) [1+exp(2L-2 beta x^2+2q(x))]^(-1/2) / Z(epsilon).
```

No branch adds continuity, symmetry, or an unrecorded uniformity assumption.

## Branch assembly checks

| regime | checked proof path | conclusion retained |
| --- | --- | --- |
| `0<beta<1/2` | Pointwise extraction of `epsilon`, domination by `phi(x) exp(beta x^2-q(x))`, and Scheffe | Evidence tends to its finite integral constant; the `X` law converges in TV to the normalized displayed density. |
| `beta=1/2` | Exact `z=x/sqrt(2L)` density, four-region mass bounds, normalizer, and Scheffe in `R2_FINITE_TAIL_CRITICAL_TV_REPAIR_20260914.md`, independently audited in `R2_FINITE_TAIL_CRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md` | Evidence has the asymmetric `epsilon sqrt(L)` constant and the scaled `X` law has the two half-interval density. |
| `beta>1/2` | Exact signed centered-square density, endpoint and two-tail bounds, normalizer, and Scheffe in `R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md`, independently audited in `R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md` | Evidence has the two-sign integral constant and `(sgn X,X^2-L/beta)` converges in TV to its asymmetric density. |

For the subcritical branch, finite tail limits bound `q` below outside a
compact set, so the proposed dominator is integrable precisely because
`beta<1/2`. Its normalized limit has positive finite mass, hence the stated
Scheffe application is valid. At `beta=1/2` and `beta>1/2`, the two audited
repairs use the same exact likelihood and the same `q_-`, `q_+` convention;
the unequal sign weights are therefore compatible rather than an additional
assumption.

## Assembly decision

All three branches compose into one finite-tail scalar Gaussian-product
theorem under the displayed hypothesis. The word `complete` applies only to
this conventional analytic package. No result here transfers to general
tails, arbitrary noncompact fibres, NSR-S, or a priority claim. Integration
into a visible submission manuscript remains blocked by the primary-source
gate.
