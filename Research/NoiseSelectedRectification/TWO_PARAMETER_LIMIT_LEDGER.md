# Terminal-Time and Refresh-Noise Limit Ledger

Status: active boundary correction, 2026-08-04.

The radial programme has two independent small parameters:

- `epsilon = 1-t`, the distance to terminal interpolation time;
- `c`, the OU source-refresh variance.

They must not be conflated. `RadialTwistFullFixedCentreLimit.lean` proves, for
each fixed `c>0`,

```text
epsilon -> 0+:
v_c(1-epsilon, G_(c,1-epsilon)(x0)) -> T(x0)-sqrt(1-c)x0.
```

This is a terminal regularity theorem. It does not prove the bulk
vanishing-refresh statement required by the generator programme:

```text
c -> 0+, with fixed t<1:
v_c(t,z) -> v_0(t,z),
```

nor does it justify a joint corner limit or interchange of the limits.
`TwoParameterLimitOrderObstruction.lean` formalizes the elementary profile
`c/(c+epsilon)`: its terminal limit at fixed positive `c` is one, whereas its
refresh limit at fixed positive `epsilon` is zero. Thus a uniform two-parameter
estimate is logically necessary. The file also certifies distinct positive
corner paths: the diagonal has limit `1/2`, while `epsilon=c^2` has limit `1`,
and derives the explicit nonexistence of a joint limit on the positive corner.

## Dependency correction

The actual route has two tracks that meet only after both close:

1. **Terminal track:** fixed `c`; actual characteristic construction,
   fixed-centre-to-advected tracking near `t=1`, and endpoint integrability.
2. **Refresh track:** fixed preterminal `t`; identify the `c -> 0` posterior
   limit, control it along characteristics, and prove a common time envelope.

Only then may dominated convergence identify the `c -> 0` endpoint, and only
after a uniform first-order remainder may one differentiate in `c` to define
the viscosity generator.

The contracted centre `G_(c,t)(x0)` is an exact affine comparison curve, but
it is neither the refreshed sample path nor a proved posterior ODE
characteristic. `RadialTwistContractedReferenceCurve.lean` records this
boundary algebraically.

## Acceptance gate

Any promotion theorem must state which parameter tends to zero. A theorem
proved in one row of the following grid cannot discharge another row:

| Limit | Current status |
|---|---|
| `epsilon -> 0+`, fixed `c>0`, fixed centre | Lean proved |
| `epsilon -> 0+`, fixed `c>0`, actual characteristic | open |
| `c -> 0+`, fixed `t<1`, fixed observation | open |
| `c -> 0+`, advected and integrated over `t` | open |
| joint `(c,epsilon) -> (0,0)` with a stated scale law | open |
| first-order endpoint quotient in `c` | open |

This ledger is a proof-state correction, not a negative result about the main
conjecture.
