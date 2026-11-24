# R4 coalescing-contact manuscript build replay

Status: **passed source-build replay; not a priority or publication gate.**
This records the manuscript integration of the recovered Berglund--Gentz
primary comparator. It does not establish originality, journal fit, or
submission readiness.

## Reproducible command

From `manuscript/r4_coalescing_contact`, run twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Both passes completed on 2026-09-14. The final PDF is four A4 pages titled
*Uniform Small-Noise Transitions for Coalescing Algebraic Contacts*. The
second-pass log contains no `Warning`, `Undefined`, `Overfull`, `Underfull`,
or `LaTeX Error` diagnostic.

## Scope-text check

Extracted PDF text contains the new related-work statement that
Berglund--Gentz gives parameter-uniform nonquadratic pitchfork capacity
crossover with multiple nearby saddles and that its capacity/first-passage
object does not directly instantiate the manuscript's positive evidence
integral. It also retains the statement that the theorem-level priority
comparison is in progress and that the draft makes no first-discovery claim.

This confirms source integration and scope wording only. The required
theorem-level comparison remains incomplete as recorded in
`R4_COALESCING_CONTACT_PRIMARY_PRIORITY_AUDIT_20260914.md`; R4 remains
`priority_unverified` and not submission-ready.

## Normalized-law comparator refresh

After recovery of the archived Helin--Kretschmann arXiv PDF, the same command
was run twice again on 2026-09-14. The final four-page PDF cites both SSW and
Helin--Kretschmann as unique-nondegenerate Gaussian-Laplace comparators. Its
second-pass log again has no `Warning`, `Undefined`, `Overfull`, `Underfull`,
or `LaTeX Error` diagnostic. The added citation records prior normalized-law
methodology only; the PDF retains the no-first-discovery statement and does
not change R4's `priority_unverified` status.
