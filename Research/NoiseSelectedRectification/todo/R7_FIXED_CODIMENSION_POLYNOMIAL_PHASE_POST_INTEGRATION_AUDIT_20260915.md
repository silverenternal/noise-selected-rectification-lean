# Post-integration audit: R7 fixed-codimension polynomial phase (2026-09-15)

Status: **passed for manuscript integration.** This is an independent audit
of the assembled theorem and proof in
`manuscript/r2_beta_phase/log_tail_fixed_codimension_polynomial_phase_extension.tex`,
against the local normalizer evidence, the joint-TV audit, and the prior
combined audit. No mathematical defect material enough to prevent integration
was found. This result remains a theorem for a fixed finite-dimensional
explicit Gaussian family; this audit does not establish priority, novelty, a
general noncompact-fibre theorem, journal suitability, or submission readiness.

## Probability convention and scope

The required normalized-law convention is now literal: lines 10--13 define
`P_{d,beta,epsilon}` as the normalized tilted Gaussian product law and its
normalizer. The theorem's convergence statements are introduced as
`epsilon downarrow 0` at line 22, so the TV arrows have an unambiguous
probability-law interpretation. The final scope sentence (lines 160--165)
correctly restricts the claim to fixed finite-dimensional explicit Gaussian
families.

## Exact reduction, roots, and normalizers

Passed.

* Lines 61--69 give
  `Z = epsilon^d K_L / sqrt(2 pi)` with
  `K_L = integral t^(-1/2)(1+t)^(-q)(1+exp(S_L(t)))^(-d/2) dt`.
  This agrees with the checked conditional Gaussian determinant, including
  the absence of an extra factor two after `t=x^2`.
* Lines 71--85 correctly use
  `S_L'(t)=1/d-2 beta/(1+t)`, the unique positive root for
  `q <= 1/2`, and
  `T_L=2dL+2q log(1+T_L)`. The critical refinement
  `T_L=2dL+log(2dL)+o(1)` is correct.
* Lines 87--118 reproduce the three audited normalizer limits:
  `B(1/2,q-1/2)` in the integrable regime,
  `K_L=log(1+T_L)+O(1)` at criticality, and
  `K_L~T_L^(1/2-q)/(1/2-q)` below criticality. The soft-cutoff estimates
  have the correct derivative and exponential constants, including for
  negative fixed `beta`.

The normalizer exposition is condensed at lines 99--102 and 110--116, but
it states the needed inequalities and reductions. The full quantitative
derivations are independently recorded in
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_NORMALIZER_EVIDENCE_20260915.md`;
the compression does not leave a missing hypothesis or an invalid inference.

## Joint densities and total variation

Passed.

* Lines 120--129 use the exact fibre Jacobian
  `dy=epsilon^d exp(x^2/2)(1+x^2)^(-q) dw`. It cancels the base
  `X`-Gaussian density and yields the audited density (46), with no
  missing codimension or sign factor.
* In the integrable regime, the limiting density has the Beta normalizing
  constant and both prelimit and limit are probability densities on the same
  `(x,w)` space. Scheffe's lemma therefore applies (lines 130--133).
* At criticality, the per-sign transformation and Jacobian in (47) contain
  the required factor `A_L/(2 sqrt(1-exp(-A_L u)))`. The residual
  multiplier has the stated almost-everywhere cutoff at `u=1`; with
  `K_L/A_L -> 1`, the limit is the fair-sign,
  uniform-coordinate, standard-`d`-Gaussian product density. The null
  sets at `u=0,1` and `w=0` are harmless, so Scheffe applies.
* In the subcritical regime, the `x=sqrt(T_L)z` Jacobian in (48), the
  cutoff at `abs(z)=1`, and the coefficient
  `kappa |z|^(-2q)` are correct. Its mass is
  `2 kappa/(1-2q)=1`, including when `q<0`. This again supplies the
  common-space probability-density conditions for Scheffe.

The reference to (45) at line 153 is shorthand for the immediately
preceding consequence `K_L~T_L^kappa/kappa` established at line 117.
It is a minor citation compression, not a mathematical gap.

## Calibration check

Passed. Lines 160--163 correctly specialize to `d=1` and `beta=0`.
They also correctly identify `beta=1/(2d)`, rather than `beta=1/2`,
as the fixed-codimension phase boundary.

## Audit conclusion

The integrated section is mathematically consistent with all three
pre-integration evidence records. It may be treated as an integrated,
proof-backed fixed-family manuscript result. The claim ledgers and readiness
materials must continue to distinguish that fact from unverified novelty,
priority, and submission claims.
