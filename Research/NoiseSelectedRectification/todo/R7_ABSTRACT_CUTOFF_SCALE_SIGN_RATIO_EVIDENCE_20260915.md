# R7 abstract cutoff-scale sign-ratio evidence (2026-09-15)

Status: **conventional proof complete and independently audited for the
displayed conditional Gaussian-fibre class.** This is not a priority,
originality, general noncompact-fibre, joint-TV, Q2, or submission claim.

## Advance and exact theorem

`manuscript/r2_beta_phase/log_tail_abstract_cutoff_scale_extension.tex`
isolates the two-sided R7 sign criterion from the explicit formula `H_eta`.
It proves the sign-ratio iff for any already-derived representation

```text
I_s(ell) = integral h(t)/sqrt(a_s(H(t))^2 + exp(S_ell(t))) dt,
```

provided the following independently checkable data hold: monotone absolutely
continuous cumulative scale `H`, sign-separated cutoff `T_ell`,
`E_in=integral_0^T h exp(S_ell)=o(M_ell)`,
`E_out=integral_T^infinity h exp(-S_ell/2)=o(M_ell)`, equal physical branch
prefactors, bounded positive Borel branch coefficients, and full tail
coverage by `M_ell=H(T_ell)`. It concludes

```text
P_ell(X>0)-A_+(M_ell)/(A_+(M_ell)+A_-(M_ell))->0,

sign convergence iff the cumulative ratio converges for all M -> infinity.
```

The proof uses rationalization below the cutoff, the exponential envelope
above it, monotone substitution, a denominator floor, and tail coverage.
It does not assume either displayed conclusion.

## R7 instantiation

For existing R7 set `H=H_eta`, `h=w_eta`, `S_ell=S_L`, and `T_ell=T_L`.
`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_INDEPENDENT_AUDIT_20260914.md`
already verifies the selected-root sign split, both relative error bounds,
equal signed-`x^2` factors `1/2`, and onto-tail coverage for `eta<=1`.
Thus the abstraction recovers R7 exactly and adds no unproved log-power fact.

## Necessary boundaries and finite counterexamples

These are necessary for this formula/proof interface, not claimed logically
necessary for every possible sign theorem.

* Without `E_in=o(M)`, let `H(t)=t`, `T=ell`, `S=0` before `T`, and make `S`
  grow linearly after it. For `a_+=1,a_-=2`, the retained ratio is `2/3`,
  while the leading physical ratio is `sqrt(5)/(sqrt(5)+sqrt(2))`.
* If the physical factors are `2I_+` and `I_-` with `I_+=I_-`, physical sign
  mass is `2/3`, but the stated cumulative ratio is `1/2`.
* Cofinal scale samples do not suffice for the iff. Let `N_0=2`,
  `N_(k+1)=N_k^2`, `a_-=1`, and on equal halves of each `[N_k,N_(k+1))`
  set `1/a_+` to `3/2,1/2` for even `k` and `1/2,3/2` for odd `k`.
  Then `R(N_k)=1/2`, while midpoint limits alternate between `3/5` and
  `1/3`.
* From `I_s=A_s+o(M)` alone a ratio need not be controlled if `A_++A_-=o(M)`:
  `A_+=A_-=log(1+M)` with permitted errors `sqrt(M),0` illustrates this.
  The required denominator floor rules out that defect.

## Decision

This is an unintegrated reusable proof interface. Its manuscript consequence
is a possible generalization paragraph only after a second concrete model
derives the certificate. The minimal potentially publishable R7 range remains
the exact log-power family; R7 remains `priority_unverified`.
