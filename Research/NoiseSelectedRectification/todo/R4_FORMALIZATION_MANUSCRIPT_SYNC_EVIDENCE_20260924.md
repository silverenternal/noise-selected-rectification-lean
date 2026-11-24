# R4 formalization/manuscript synchronization — 2026-09-24

## Exact inconsistency

The scope paragraph in `manuscript/r4_coalescing_contact/main.tex` still said
that the integral estimates behind displays (13) and (14) had not been
formalized. That statement became false after registration of the
all-separation moment, normalized-density, probability-law, and direct
event-supremum modules.

## Corrected boundary

The manuscript now records that the positive-Hölder-constant Lean interface
covers the literal displays (13)--(15), normalizer positivity, both exact
probability laws, and the conventional measurable-event-supremum
interpretation of (14). It cites the registered lead modules
`R4AllSeparationUniformRatio20260924`,
`R4BranchAdaptedDensityTVBound20260924`, and
`R4ConventionalSetwiseTVBridge20260924`.

The prose explicitly preserves the boundary that the manuscript's
zero-Hölder-constant constant-prior specialization is analytically immediate
but is not covered by the Lean theorem requiring a positive Hölder constant.
No priority, general NSR-S, or submission-readiness claim was added.

## Replay

Two successive commands

```text
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

completed successfully in `manuscript/r4_coalescing_contact` and produced an
eight-page PDF. `git diff --check` is included in the next integration replay.
