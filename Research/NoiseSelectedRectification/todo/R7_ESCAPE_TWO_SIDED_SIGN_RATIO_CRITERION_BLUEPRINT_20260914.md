# R7 two-sided escaped-sign ratio criterion blueprint (2026-09-14)

Status: **conventional proof and independent audit complete for the displayed
exact family; readable source comparison and manuscript integration pending.**
This has no priority claim.

## Paper predecessor and target

This atom strengthens the one-varying-branch reciprocal-Cesaro criterion in
the active R7 logarithmic-tail manuscript. It retains the exact Gaussian
log-power family and the escaped phases `eta <= 1`, but permits independent
bounded Borel normal coefficients on both sign branches.

Let `H=H_eta`, `M_L=H(T_L)`, and let Borel
`a_+,a_-:[0,infinity)->(0,infinity)` obey `0<c0<=a_s<=c1<infinity`. Define

```text
c(x)=a_+(H(x^2)) for x>=0,   c(x)=a_-(H(x^2)) for x<0,
A_s(M)=integral_0^M a_s(u)^(-1)du,
R(M)=A_+(M)/(A_+(M)+A_-(M)).
```

The scoped conclusion is

```text
P_epsilon(X>0)-R(M_L)->0,

the posterior sign marginal converges iff R(M) converges,
and its positive limiting mass is lim R(M).
```

## Falsification and separation

The proof must retain equal Gaussian sign prefactors and a uniform
`o(M_L)` cutoff replacement on both branches; failure of either invalidates
the ratio formula. It must also use the established fact that `M_L` traverses
every sufficiently large positive value before promoting an epsilon-limit to
the stated iff.

For a separating test, let `R_0=2`, `R_(n+1)=R_n^2`, define `b=1` on
`[0,R_0)`, and set `b=1` on the even blocks and `b=2` on the odd blocks
`[R_n,R_(n+1))`.  Set
`a_+=b`, `a_-=2b`. Both individual reciprocal-Cesaro means oscillate at
block endpoints, while `A_-=A_+/2` exactly, so `R=2/3` identically. The
target therefore cannot require either branch mean to converge.

The result would concern the sign marginal only. It cannot imply joint TV,
tail-limit necessity, a general slowly-varying theorem, arbitrary
noncompact fibres, priority, or submission readiness.

## Completion and remaining gate

The uniform two-branch cutoff replacement, denominator ratio algebra,
cutoff-coordinate iff, and fully defined alternating-block separation have
all passed the independent audit
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`.
Readable primary-source comparison remains required before manuscript
integration.
