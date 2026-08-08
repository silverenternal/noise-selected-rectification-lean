# Gaussian Rotation Recurrence

Status: analytic derivation to be checked in Lean after the Mathlib dependency
is available. It is not yet a promoted theorem.

## Invariant planar family

Let both marginals be the standard Gaussian on `R^2`. Write `J` for the
quarter-turn matrix and

```text
C = r (cos(theta) I + sin(theta) J),   0 <= r <= 1,
```

for the cross-covariance of a centered jointly Gaussian coupling. Gaussian
mixing with variance parameter `c` sends `r` to `sqrt(1-c) r` while preserving
the source marginal. For one exact rectification step, the interpolation
covariance is

```text
a_t I,
a_t = (1-t)^2 + 2 r cos(theta) t(1-t) + t^2.
```

The conditional-expectation velocity is linear. All of its matrices lie in
the commuting algebra spanned by `I` and `J`, so the endpoint map is a planar
rotation. Its angle is

```text
phi_r(theta)
  = integral_0^1 r sin(theta) / a_t dt
  = r sin(theta) arccos(r cos(theta))
      / sqrt(1 - r^2 cos(theta)^2),
```

for `0 < theta < pi` and `0 <= r < 1`. The second equality follows from
`x = t/(1-t)` and an elementary completed-square integral.

## Exact checks

- `phi_0(theta) = 0`: independent Gaussian coupling rectifies to identity.
- `lim_{r -> 1} phi_r(theta) = theta`: an unperturbed deterministic rotation
  remains a nonoptimal straight fixed point.
- At small angle,
  `phi_r(theta)/theta -> r arccos(r)/sqrt(1-r^2) < 1` for `0 < r < 1`.
- If `r = sqrt(1-c)`, differentiation at `c = 0` gives

```text
phi_{sqrt(1-c)}(theta)
  = theta
    - (c/2) (theta - sin(theta) cos(theta)) / sin(theta)^2
    + O(c^2).
```

Near zero this becomes `theta (1 - c/3 + O(c^2 + theta^2))`.

## Candidate sharp theorem

The calculation suggests a genuine schedule dichotomy on this invariant
family:

1. prove `0 < phi_r(theta) < theta` for `0 < r < 1` and
   `0 < theta < pi`;
2. prove that `c_k -> 0` and `sum c_k = infinity` force
   `theta_k -> 0` for
   `theta_(k+1) = phi_{sqrt(1-c_k)}(theta_k)`;
3. construct summable schedules for which a positive limiting angle remains.

If all three hold, persistent noise is not a heuristic: nonsummability is the
sharp symmetry-breaking condition for this Gaussian rotation family. This is
only a restricted theorem, but it supplies the exact local mechanism that the
abstract VPSP statement previously lacked.

## Analytic proof mechanism found

The strict angle inequality reduces to a one-variable trigonometric inequality,
not a trajectory argument. Put

```text
u = arccos(r cos(theta)),
d = sqrt(1 - r^2 cos(theta)^2).
```

For fixed `theta`, differentiation in `r` gives

```text
partial_r phi_r(theta)
  = sin(theta) [u - r cos(theta) d] / d^3.
```

This is positive. If `cos(theta) <= 0`, positivity is immediate. Otherwise set
`x = r cos(theta) = cos(u)`. The remaining inequality is

```text
u > cos(u) sin(u),
```

which follows from `sin(2u) < 2u` for `0 < u < pi/2`. Since
`phi_0(theta) = 0` and `phi_1(theta) = theta`, strict monotonicity in `r`
proves `0 < phi_r(theta) < theta` for `0 < r < 1`.

This derivative also supplies the schedule argument. A decreasing angle
sequence has a limit `L >= 0`. If `L > 0`, continuity and compactness give a
positive lower bound for `partial_r phi` on angles in `[L, theta_0]` and
`r` sufficiently close to one. Because
`1 - sqrt(1-c) >= c/2`, each step loses at least a constant times `c_k`;
`sum c_k = infinity` is then impossible while angles stay nonnegative. Hence
`L = 0`. Conversely, on a compact interval bounded away from zero the same
derivative has a finite upper bound, so a schedule with sufficiently small
`sum c_k` cannot remove the entire initial angle. This gives the proposed sharp
nonsummable/summable dichotomy, subject to formalizing the compactness bounds.

## Proof obligations

- fix the cross-covariance orientation and conditional-expectation convention;
- prove joint covariance positivity for `r < 1`;
- derive the linear ODE endpoint rather than assuming it is a rotation;
- prove the integral identity and strict angle inequality;
- control the nonuniform remainder as both `c` and `theta` approach zero;
- distinguish constant-noise convergence from vanishing-noise convergence;
- compare the resulting theorem explicitly with
  Hertrich--Chambolle--Delon Theorem 18.
