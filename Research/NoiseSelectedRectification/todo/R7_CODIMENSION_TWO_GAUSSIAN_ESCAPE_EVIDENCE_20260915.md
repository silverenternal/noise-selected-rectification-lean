# R7 codimension-two Gaussian escape evidence (2026-09-15)

Status: **conventional proof complete for the displayed exact family;
independent audit required.** It proves no priority, originality, general
noncompact-fibre, joint-TV, Q2, or submission result.

## Exact model and normalizer

Use the model fixed in
`R7_CODIMENSION_TWO_GAUSSIAN_ESCAPE_BLUEPRINT_20260915.md`.  Conditional on
`X=x`, the two normal coordinates integrate exactly as

```text
integral_R2 phi_2(y) exp(-b_s(|x|)^2 exp(-x^2/2)|y|^2/(2 epsilon^2)) dy
  = (1+b_s(|x|)^2 exp(-x^2/2)/epsilon^2)^(-1).
```

Writing `S_L(t)=t^2/2-2L` and using the two signs gives the exact identity

```text
Z_b(epsilon) = epsilon^2/sqrt(2 pi) [I_+(L)+I_-(L)],
I_s(L) = integral_0^infinity dt/(b_s(t)^2+exp(S_L(t))).                 (1)
```

There is no missing factor of two: the original `x` integral splits into the
two half-lines, each parametrised once by `t=|x|`.

## Cutoff certificate

Let `T_L=2 sqrt(L)`, so `S_L(T_L)=0`, and `M_L=T_L`.  Then `S_L` is
nonpositive before the cutoff and nonnegative after it.  Directly,

```text
E_in(L) = integral_0^T exp(S_L(t)) dt <= 2/T,
E_out(L) = integral_T^infinity exp(-S_L(t)) dt <= 1/T.                  (2)
```

For the first bound write `t=T-u`; then
`S_L(t)=-Tu+u^2/2<=-Tu/2` for `0<=u<=T`.  For the second write `t=T+u`;
then `S_L(t)=Tu+u^2/2>=Tu`, giving the stated integrals.  Both are
`o(M_L)`.  The map `L -> M_L=2 sqrt(L)` covers every positive real scale,
so it meets the exact-tail-coverage requirement.

## Power-kernel cutoff lemma and application

The existing abstract proposition has the special `p=2` kernel.  The same
one-line proof gives the following scoped extension.  If `p>=1`,
`a:[0,infinity)->[c0,c1]` is measurable, and `h` is nonnegative measurable
with a finite leading integral and finite displayed error integrals, then

```text
J_p = integral h(t)/(a(t)^p+exp(S(t)))^(1/p) dt,
```

then below a sign-separated cutoff, the mean-value theorem gives

```text
0 <= 1/a - 1/(a^p+q)^(1/p) <= q/(p c0^(p+1))  (0<=q<=1),
```

while above it the integrand is at most `exp(-S/p)`.  Consequently the
inner error `integral h exp(S)=o(M)` and the outer error
`integral h exp(-S/p)=o(M)` imply

```text
J_p = integral_0^T h(t)/a(t) dt + o(M).                                  (3)
```

For the candidate use `p=1`, `h=1`, and `a_s(t)=b_s(t)^2`.
Equation (2) is precisely this certificate, and (3) yields

```text
I_s(L) = A_s(M_L)+o(M_L),
A_s(M) = integral_0^M b_s(t)^(-2) dt.                                    (4)
```

Since `M/c1^2 <= A_s(M) <= M/c0^2`, ratio perturbation in (1) proves

```text
P_{b,epsilon}(X>0)
 - A_+(M_L)/(A_+(M_L)+A_-(M_L)) -> 0.                                    (5)
```

Tail coverage makes the displayed sign marginal converge if and only if the
right-hand cumulative ratio converges as `M->infinity`.  In particular, for
constant `b_+=u_+` and `b_-=u_-`,

```text
Z_b(epsilon) ~ epsilon^2 (2 sqrt(L))/sqrt(2 pi)
                 (u_+^(-2)+u_-^(-2)),
P(X>0) -> u_+^(-2)/(u_+^(-2)+u_-^(-2)).                                  (6)
```

This is a sign-marginal statement only.  It does not assert a joint escape
coordinate total-variation theorem, although normal-coordinate changes are
available for a later separately audited route.

## Finite numerical regression

For `b_+=1,b_-=2`, quadrature of (1), split at `T_L`, produced:

| `L` | `I_+/T_L` | `I_-/T_L` | positive sign mass |
| --- | ---: | ---: | ---: |
| 4 | 0.99297722 | 0.26945190 | 0.78656077 |
| 9 | 0.99871286 | 0.25916119 | 0.79396889 |
| 16 | 0.99959668 | 0.25526322 | 0.79658030 |
| 25 | 0.99983522 | 0.25340251 | 0.79780173 |

These approach the analytic values `1`, `1/4`, and `4/5`.  This is a
regression check, not evidence replacing the proof.

## Comparison and boundary

| feature | current R7 exact family | codimension-two candidate | closest readable records |
| --- | --- | --- | --- |
| ambient Gaussian dimension | 2, one normal coordinate | 3, two normal coordinates | Hwang 1980 treats compact/finitely-component minima, so excludes both noncompact lines at its checked theorem scope |
| normal integral | square-root kernel (`p=2`) | reciprocal kernel (`p=1`) | Hult--Lindskog 2006 is fixed-measure regular variation, not either noise-indexed Gaussian posterior kernel |
| escape scale | `epsilon` times a log-tail cumulative scale | `epsilon^2 sqrt(log(1/epsilon))` | neither checked source supplies this exact model or sign-ratio iff |
| two Borel branches | reciprocal first powers in the active R7 kernel | reciprocal squares | no checked source gives arbitrary bounded Borel branches with this posterior ratio |
| conclusion here | active source includes selected joint-TV laws | only exact normalizer and sign marginal established here | comparison is bounded, not an exhaustive literature result |

The Hwang statement and its literal compactness exclusion are documented in
`R7_HWANG_1980_FRESH_PRIMARY_REPLAY_AND_CURRENT_SCOPE_AUDIT_20260915.md`.
The Hult--Lindskog comparison is documented in
`R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`.  Those records do
not show that this candidate is new, and no source screen in this record is
claimed exhaustive.  The appropriate disposition is therefore
`priority_unverified` pending independent audit and direct source recovery.
