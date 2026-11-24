# R4 current manuscript replay (2026-09-14)

Status: **passed source-build and claim-boundary replay; not a priority or
submission gate.** This checks the active R4 fallback source after the latest
primary-comparator records. It does not make the comparison complete.

## Reproducibility

The active source is `manuscript/r4_coalescing_contact/main.tex` with
SHA-256 `2183dc6de0d81d217924cdbb9b4b98e3cc372c1d9d8aeab4a5af1d69f3a0931d`.
From that directory, the following completed twice with exit zero:

```text
pdflatex -interaction=nonstopmode -halt-on-error \
  -output-directory /tmp/nsr_r4_release_20260914 main.tex
```

The generated PDF has SHA-256
`9e793eb9e7b1df068bb39f55e4713f5300635bd7a1db0696aac29ea5e7c4ad15`.
`pdfinfo` reports title *Uniform Small-Noise Transitions for Coalescing
Algebraic Contacts*, four A4 pages, and PDF 1.7. The second-pass log has no
`Warning`, `Undefined`, `Overfull`, `Underfull`, `LaTeX Error`, or TeX error
marker.

The four pages were rendered at 150 dpi with `pdftoppm`. Direct inspection of
the original title/abstract and reference pages found legible type, complete
displayed formulae and citations, and no clipping, overlap, missing glyph, or
black-square rendering defect. A sparse montage preview was traced to its
canvas geometry and was not used as layout evidence.

## Scope-text check

Text extraction confirms that the source says its theorem-level priority
comparison remains in progress and makes no first-discovery claim. Its final
scope section also excludes the words `novel`, `first`, and
`submission-ready` until the primary-source comparison is complete. These
statements match
`R4_DIRECT_UNIFORM_DEGENERATE_RETRIEVAL_EVIDENCE_20260914.md`: recovered
sources establish important partial precedents, while the direct comparison
remains insufficient.

## Disposition

R4 is reproducibly compiled as a four-page proof-review fallback. This does
not verify journal fit, establish a source-excluded result, complete the
normalized-law comparison, or permit a publication/priority claim. Its
correct status remains `priority_unverified`.
