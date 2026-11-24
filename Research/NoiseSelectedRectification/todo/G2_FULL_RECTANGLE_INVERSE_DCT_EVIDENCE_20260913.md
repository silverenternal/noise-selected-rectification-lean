# Actual full-normal compact-tangent inverse integral limit

Blueprint: `todo/G2_FULL_RECTANGLE_INVERSE_DCT_BLUEPRINT_20260913.md`.
Modules:

- `P2FullRectangleRescaledDCT.lean`
- `P2ActualFullRectangleDCT.lean`

Successful check logs:

- `todo/G2_FULL_RECTANGLE_ANALYTIC_DCT_CHECK_20260913.log`
- `todo/G2_FULL_RECTANGLE_ACTUAL_DCT_CHECK_20260913.log`

## Verified actual result

`exists_actualRectangle_fullNormal_tangent_limit` takes only clean
compatibility, local stratum ownership, Gaussian-prior compatibility and a
literal stratum point x. It derives r>0 and an actual inverse rectangle

```text
C = closedBall(a0,r) × closedBall(t0,r),
(a0,t0) = ofLp(Phi(x)).
```

Every point of toLp(C) is in the actual chart target, the local inverse
agrees with the chart inverse, and that inverse is C1 there. These exact
same-cell certificates are returned together with the integral limit.

Define the actual raw residual and live multiplier:

```text
R(q) = residual(Xi(toLp(q))),
H(q) = |det D(Xi∘e)(e^-1(toLp(q)))| * c_d gaussianWeight(Xi(toLp(q))),
P_epsilon(v,t) = (a0+epsilon*v,t),
D_epsilon = P_epsilon^-1(C).
```

The theorem proves

```text
integral_(v,t) 1_D_epsilon(v,t) H(P_epsilon(v,t))
  exp(-norm(R(P_epsilon(v,t)))^2/(2 epsilon^2))
→ integral_(v,t) 1_closedBall(t0,r)(t) H(a0,t)
  exp(-norm(DR(a0,t)(v,0))^2/2).
```

Both integrals range over the entire raw normal×tangent product volume.
There is no fixed normal truncation on the right. The tangent cell remains
compact, and its base point varies with t. The coefficient is exposed as
`actualRectangleLimit`; its residual and multiplier definitions are
`actualRawResidual` and `actualRawMultiplier`.

## Derived domination and pointwise limit

The generic analytic theorem `tendsto_rescaledRectangleIntegral` is proved
from explicit geometric clauses, not a proposed limit or majorant. The
actual theorem discharges all of those clauses from owned F-side geometry:

- C1 regularity supplies differentiability of the *actual* R at each point
  (a0,t), including all t in the closed tangent cell.
- Owned zero-slice recognition proves R(a0,t)=0 for every such t.
- Actual projection contractivity gives norm(a-a0)≤norm(R(a,t)) throughout C.
- The live full Jacobian and actual Gaussian prior give H continuous on C.

Compactness supplies a finite bound B on |H|. The projection inequality,
normal rescaling and the actual domain indicator prove the global envelope

`B exp(-norm(v)^2/2) 1_closedBall(t0,r)(t)`.

Its integrability follows from full normal Gaussian integrability and the
finite tangent volume. For each fixed (v,t) with t in the tangent cell,
the normal-coordinate indicator is eventually one; HasFDerivAt.lim_real
proves the actual residual rescaling limit. Outside the tangent cell both
the family and limit vanish. DCT then proves the full product integral limit.

## Physical interpretation and remaining identification

The modules prove the actual rescaled-coordinate integral limit. The
separate exact normal-only affine/Haar change-of-variables helper and actual
same-cell COV convert it to physical mass divided by epsilon^rank. The
returned geometry allows that assembler to use exactly this C, rather than
silently switching to a different ball or allocation cell.

No intrinsic Hausdorff/normal-Gram coefficient identification, cross-cell
summability, global numerator/denominator asymptotic, or general posterior
law is asserted here. The local coefficient retains the true differential
DR(a0,t) and the live base-slice multiplier H(a0,t).

## Verification

Both modules pass focused Lean checks with exit code 0 and no warnings.
Their theorem boundaries contain exactly `propext`, `Classical.choice`,
and `Quot.sound`; no sorry or user axioms occur. Normal Lake-path oleans
were emitted for the physical-mass assembler. No existing integration,
ledger or build-root file was edited by this subtask.
