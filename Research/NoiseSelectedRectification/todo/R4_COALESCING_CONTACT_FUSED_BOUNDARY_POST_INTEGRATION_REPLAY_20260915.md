# R4 fused-boundary post-integration replay

Status: **passed source reproducibility and scope replay; `priority_unverified`.**

This record replays the integration of the quantitative fused-boundary result
into the active R4 manuscript. It relies on, but does not replace, the
complete scalar proof record
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md`, the independent
atom audit `R4_COALESCING_CONTACT_FUSED_BOUNDARY_INDEPENDENT_AUDIT_20260914.md`,
and the closest-source boundary
`R4_COALESCING_CONTACT_PRIMARY_COMPARATOR_20260914.md`. The latter records
checked partial precedents and leaves the direct theorem-level priority screen
open.

## Integrated statement and scope

`manuscript/r4_coalescing_contact/main.tex` now states and proves its
Theorem `thm:fused`. For the literal scalar kernel

```text
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
```

with positive integer `m,n`, it gives the explicit bounds for
`abs(lambda) <= 1`

```text
abs(H(lambda)-H(0)) <= J_(m,n) abs(lambda),
d_TV(Pi_lambda, Pi_0) <= J_(m,n) abs(lambda)/b_(m,n),
```

and deduces the actual rescaled fused law when
`tau / epsilon^(1/(m+n)) -> 0`. The stated two-parameter rate requires a
globally Lipschitz prior. It does not claim a normal-form theorem,
multidimensional extension, uniform control for unrestricted `lambda`,
literature priority, novelty, Q2 classification, or submission readiness.

## Replay

The audited source SHA-256 was

```text
5d4b11df82a5921be406d1f3d1e873f310b252313a899390713aabcf5c6b688b
```

From `manuscript/r4_coalescing_contact`, the following command completed
twice on 2026-09-15:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r4_fused_integration_20260915 main.tex
```

The final PDF had SHA-256

```text
c9ccfe54cbf3b195a8da0b1720a871069f75347171193f54dbd0797dc287ccfc
```

`pdfinfo` reported a five-page A4 PDF with the expected title. The final log
had no matches for `Warning`, `Undefined`, `Overfull`, `Underfull`,
`LaTeX Error`, or a TeX error marker. `pdffonts` reported every font embedded.

The scalar scale-algebra calibration was separately replayed by

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build Research.NoiseSelectedRectification.R4CoalescingContactLeanAtoms
lake env lean scripts/NSRTrustedBoundary.lean
```

It passed at 8655 jobs and the boundary script checked 11187 VPSP
declarations. As documented in the independent audit, this Lean module
formalizes scale algebra only; it is not a formalization of the integral
estimates.

## Decision

The fused-boundary refinement satisfies the active manuscript integration
conditions: a complete scoped proof, an independent audit, and a bounded
closest-source comparison all exist. It is now part of the active R4 source.
The readable direct-comparator and journal-ranking gates remain open, so the
only permissible route status is `priority_unverified`.
