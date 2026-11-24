# R4 global relative-moment manuscript integration audit

Date: 2026-09-21

Status: **passed at the stated conventional scalar scope; `priority_unverified`; not submission-ready.**

## Audit target

This is an independent post-edit audit of
`manuscript/r4_coalescing_contact/main.tex`, centered on Theorem 8,
`Global moving-parameter canonical law`. It reconciles that theorem with
`R4_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md` and
`R4_GLOBAL_RELATIVE_MOMENT_CURRENT_SOURCE_AUDIT_20260921.md`.

The theorem is present in the manuscript. This audit made the minimum
clarifying edit needed for review: the large-parameter tail argument now names
`c_n` and `K_{m,n,alpha}`, displays the tail integral estimate, and explains
why the lower bound gives the claimed moment rate. It also says explicitly in
the scope section that these integral estimates are conventional analytic
proofs, not Lean-formalized claims.

## Claim-by-claim result

| Required item | Current manuscript evidence | Verdict |
| --- | --- | --- |
| Literal scalar kernel and orders | Lines 36--81 fix positive integer `m,n`, the squared residual, `delta_epsilon`, `h_lambda`, `H(lambda)`, and `Pi_lambda`. | passed |
| (MR) | Theorem 8, equation (8), states `integral |y|^alpha h_lambda <= B (1+|lambda|)^alpha H(lambda)` for every real `lambda`, under the global Holder hypothesis. Its proof treats reflection without swapping orders, compact `|lambda|<=2`, the `L^(-n/m)` zero-root lower bound, and both outer tails. | passed |
| (Erel) | Theorem 8, equation (9), derives the relative evidence bound from the exact scaling and `||F-G||_1 <= theta rho(0) H(lambda)`. | passed |
| (TVrel) | Theorem 8 uses the actual normalizer floor `A >= (1-theta) C` and `d_TV(F/A,G/C) <= ||F-G||_1/A`; it gives `theta/(1-theta)` only for `theta<1`. | passed |
| Coalescing-path limit | The proof records `delta^alpha(1+|lambda|)^alpha=(delta+|tau|)^alpha -> 0` when `epsilon -> 0`, `tau -> 0`, and `lambda=tau/delta`. | passed |
| Boundary against overclaim | Remark 9 excludes fixed nonzero `tau`; the scope section excludes a general normal form, multidimensional theorem, arbitrary noncompact fibres, priority, novelty, and submission readiness. | passed |
| Formal status | The source now states that the global integral estimates are not Lean-formalized. Registered R4 modules remain fixed-scale calibration atoms. | passed and correctly limited |

## Reproducibility and text audit

The audited source SHA-256 is

```text
7b46fe7fcded7fdbeb67e82f53d3ac9ee55b63e4368d7161be05b44c8ac3a524
```

From `manuscript/r4_coalescing_contact`, the following command was run twice
on 2026-09-21, both times with exit status zero:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r4_moment_integration_20260921_v2 main.tex
```

The second-pass log contains no `LaTeX Warning`, `Undefined`, `Overfull`,
`Underfull`, `LaTeX Error`, or `!` diagnostic. It produced an eight-page A4
PDF with SHA-256

```text
287fa58a85585cdfc27debb21148ac291635bfc16a16c7c5eb81c1b548df97e0
```

`pdftotext` was independently checked against the source. It retains the
Holder hypothesis, every-real-`lambda` MR statement, the `theta<1` TV
condition, the `tau -> 0` boundary, and the no-priority/no-submission wording.
A direct source search finds no positive `first`, `novel`, or
`submission-ready` claim; those words occur only in explicit prohibitions.

## Disposition

The `(MR) -> (Erel) -> (TVrel)` chain is fully integrated as a conventional
scalar theorem and proof. It is not a Lean proof and does not close the
separate formalization backlog recorded in the older R4 adversarial audit.
It also does not change R4's `priority_unverified` status, any 00--05 parent
gate, or the unresolved primary-source and journal-fit gates.
