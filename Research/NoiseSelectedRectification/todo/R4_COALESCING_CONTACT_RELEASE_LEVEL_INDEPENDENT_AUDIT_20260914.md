# R4 coalescing-contact release-level independent audit

Status: **proof-package passed at its explicit scalar scope; `priority_unverified`; not submission-ready.**

This is an independent release-level check of
`manuscript/r4_coalescing_contact/main.tex`, rather than a restatement of its
own proof notes.  It checked the manuscript against the conventional T1/T2/M1
and T3 evidence, the independently audited fused-boundary atom, its formal
calibration, and the source-priority boundary.  It does not establish a new
priority claim, journal fit, or a general coalescence theorem.

## Exact audited scope

Let `m,n >= 1` be integers, `p=m+n`, and let
`rho : R -> [0,infinity)` be bounded and continuous with `rho(0)>0`.  For

```text
r_tau(x) = x^m (x-tau)^n,
E_(epsilon,tau)(A) = integral_A rho(x)
  exp(-x^(2m)(x-tau)^(2n)/(2 epsilon^2)) dx,
delta_epsilon = epsilon^(1/p),
```

the manuscript proves exactly the following.

| Component | Checked conclusion | Proof disposition |
| --- | --- | --- |
| T1 | At `tau=delta_epsilon lambda`, evidence divided by `delta_epsilon` converges uniformly for compact `lambda` to `rho(0) H(lambda)` | Passed: exact scaling plus a common integrable envelope. |
| T2 | The rescaled normalized laws converge uniformly on compact `lambda` sets in total variation to `Pi_lambda` | Passed: the normalizer lower bound and the `L1` normalization inequality have the correct factors. |
| M1 | As `lambda -> +infinity`, `H(lambda)=C_m lambda^(-n/m)+C_n lambda^(-m/n)+o(lambda^(-n/m)+lambda^(-m/n))` | Passed: the two local substitutions and exponentially small middle interval give the displayed constants. |
| T3 | For `epsilon -> 0`, `tau -> 0+`, and `tau/delta_epsilon -> infinity`, the original evidence has the two displayed separated-contact terms | Passed: moving-domain dominated convergence supplies the needed two-parameter control. |

The manuscript's global-Lipschitz `O_K(delta_epsilon)` refinement follows
from the integrable first moment of the common compact-window envelope.  It
does not assert that rate for a merely bounded continuous prior.

The separately proved fused-boundary atom in
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md` is also sound:
for `abs(lambda)<=1`, it gives its stated Lipschitz-in-`lambda` evidence and
TV bounds and consequently the subcritical `tau/delta_epsilon -> 0` limit.
It is **not integrated into the current four-page manuscript**, so this audit
does not treat the submitted draft as stating a full quantitative three-regime
phase theorem.

## Proof-chain checks

1. The compact-window envelope in manuscript equation (2) is valid for
   `lambda in [-L,L]`; its tail exponent is
   `2^(-2n-1) abs(y)^(2p)`.  The lower normalizer bound in equation (3) uses
   an interval of length two and is correctly `2 exp(-(1+L)^(2n)/2)`.
2. With `d_TV = ||.||_1/2`, the manuscript's normalization inequality gives
   the stated TV convergence without a missing factor of two.
3. In M1, the changes `u=lambda^(n/m)y` and
   `v=lambda^(m/n)(y-lambda)` yield the powers
   `lambda^(-n/m)` and `lambda^(-m/n)`, respectively.  The middle interval
   bound is exponentially smaller than both powers.
4. In T3, `a=delta_epsilon lambda^(-n/m)` and
   `b=delta_epsilon lambda^(-m/n)` equal the two displayed original-variable
   widths.  Along the specified path, `a/tau` and `b/tau` tend to zero, which
   validates the two local dominated-convergence limits.  No uniform rate on
   an unrestricted two-parameter region is claimed.
5. The fused-boundary audit independently verifies the derivative sign,
   its integrable envelope, the denominator floor, and the TV constants.  It
   is a scalar analytic estimate; `R4CoalescingContactLeanAtoms.lean` checks
   scale algebra only and is not evidence that the integral estimates are
   formally proved.

No contradiction was found between the theorem statements in `main.tex` and
the evidence files
`R4_COALESCING_CONTACT_ANALYTIC_EVIDENCE_20260914.md`,
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`, and
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_INDEPENDENT_AUDIT_20260914.md`.

## Reproducibility

Audited source SHA-256:

```text
2183dc6de0d81d217924cdbb9b4b98e3cc372c1d9d8aeab4a5af1d69f3a0931d
```

From `manuscript/r4_coalescing_contact`, this command was run twice with zero
exit status on 2026-09-14:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r4_release_audit_20260914 main.tex
```

The resulting four-page A4 PDF had SHA-256
`90f479434539822497f7fc7a937b85ddb586139fad8a674b62dde8885cc1b96b`.
The second-pass log had no `Warning`, `Undefined`, `Overfull`, `Underfull`,
`LaTeX Error`, or TeX error marker.  All four pages were rendered at 150 dpi
and inspected: no clipping, overlap, missing glyph, or broken reference was
observed.

The following also passed:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build Research.NoiseSelectedRectification.R4CoalescingContactLeanAtoms
lake env lean scripts/NSRTrustedBoundary.lean
```

The latter checked `11172` VPSP declarations.  The R4 Lean atoms report only
the standard trusted axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Release boundary

The manuscript accurately avoids `first`, `novel`, and `submission-ready`
claims.  The independent source audit
`R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md` leaves a direct
parameter-uniform, permanently degenerate real-Laplace/normalized-law
comparison unresolved.  A source not yet recovered cannot support either
inclusion or novelty.  The separate Q2 ranking-provider audit also has no
verified provider/year/category classification or chosen journal.  These are
release blockers, not defects in the scoped scalar proofs.

## Decision

The R4 proof package is suitable for continued proof review as a fallback
draft.  It must remain `priority_unverified` and excluded from a high-
originality Q2 submission decision until a readable theorem-level primary
comparison, a verified journal-ranking record, and a final journal-format
audit all pass.
