# R2 finite-tail supercritical joint TV self-audit

Status: **author self-audit passed; independent adversarial audit required.**
This rechecks the proof candidate in
`R2_FINITE_TAIL_SUPERCRITICAL_JOINT_TV_REPAIR_20260914.md`. It does not
promote the candidate from `audit_pending`.

## Density and Jacobian check

Start with the exact unnormalised joint density

```text
(2 pi)^(-1) exp(-x^2/2-y^2/2-a(x)^2y^2/(2 epsilon^2)) dx dy.
```

On `x=s sqrt(A+u)`, with `A=L/beta`, and
`y=epsilon v/a(x)=exp(beta u-q(x))v`, the branch Jacobians are

```text
dx = du/(2 sqrt(A))(1+u/A)^(-1/2),
dy = exp(beta u-q(x)) dv.
```

Since `a(x)^2/epsilon^2=exp(-2 beta u+2q(x))`, the two `Y` quadratic terms
become

```text
(1+exp(2 beta u-2q(x)))v^2/2.
```

Combining the Gaussian `X` factor with `dy` yields exactly
`exp((beta-1/2)u-q(x))`, so the candidate's `G_L` has neither a missing
`epsilon` factor nor an unaccounted sign/factor two.

## Borel-measurability boundary

The proof conditions on `X` first and scales `Y` by the positive Borel
quantity `epsilon/a(X)`. Thus each fibre uses ordinary one-dimensional
Lebesgue scaling, and Tonelli applies to the nonnegative integrand. It does
not invoke an unlicensed differentiable two-dimensional COV theorem for
Borel `q`.

## Normalizer and topology check

Integrating `G_L` in `v` gives

```text
sqrt(2 pi) exp((beta-1/2)u-q(x)) /
sqrt(1+exp(2 beta u-2q(x))) = sqrt(2 pi) g_L(s,u).
```

Multiplication of numerator and denominator by
`exp(-beta u+q(x))` gives the last equality with the previously audited
`g_L`. Hence the new raw normalizer is exactly `sqrt(2 pi)J_L`, not merely
asymptotically so. The passed marginal theorem supplies `J_L -> I`.

For fixed `(s,u,v)`, the tail limits give `G_L -> G_s`; the normalized
densities therefore converge almost everywhere. Both the prelimit and limit
integrate to one by the same Gaussian `v` integration. Scheffe's lemma is
applicable on counting measure times two-dimensional Lebesgue measure.

## Diagnostic check

For `beta=1`, `q_+=1`, `q_-=-1`, integrating the proposed limiting joint
density in `v` returns the recorded marginal one-sign integrals
`2.249106274360178...` and `6.113704715866495...`; their normalized positive
sign mass is `1/(1+e)`. This numerical identity is diagnostic only.

## Disposition

No error was found in the scaling, branch factor, Borel/Tonelli treatment,
normalization, or TV topology. An independent adversarial reader must still
check the proof without relying on this self-audit, so the joint-law atom
remains `audit_pending`.
