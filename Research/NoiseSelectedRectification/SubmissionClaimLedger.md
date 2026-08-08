# Submission claim ledger

Status: claim-evidence index, 2026-08-04. This is not a novelty finding,
submission decision, or replacement for the detailed proof boundary. It
states the strongest language a manuscript may use **today**, conditional on
retaining the cited external-analysis steps and their hypotheses.

## Claim matrix

| Claim class | Evidence record | Language permitted now | Language not permitted now |
| --- | --- | --- | --- |
| Fixed positive-refresh conditional field | M1/M2 Lean modules calibrate the full-branch quotient on fixed slices and construct a jointly Borel selected version with the recorded product action. | “For every fixed positive refresh and preterminal horizon, we construct a selected conditional barycentric field with the stated slice calibration and finite action.” | A raw time-indexed conditional-expectation implementation is jointly measurable, canonical everywhere, or uniquely defined pointwise. |
| Preterminal law dynamics | `RadialTwistDynamicPlanBoundary.md` documents the hypotheses and external application of AGS Theorem 8.2.1 to the selected field. | “The documented AGS application provides a superposition/dynamic plan and an a.e. trace at the fixed preterminal endpoint.” | Deterministic flow map, regular Lagrangian flow, all-path trace, or any `t=1` endpoint assertion. |
| Small-refresh analysis | The midpoint series and selected actual-kernel bridge/tail modules prove the estimates listed in `M4M5TheoremBoundary.md`. | “We formalize concrete kernel and countable-branch estimates needed for a prospective small-refresh theorem.” | Full-quotient, moving-law, dynamic-plan, or path convergence as `c -> 0`; a terminal two-scale theorem. |
| RLF regularity | The exact positive-noise quotient has only the fixed-refresh local derivative/divergence reductions recorded in `RadialTwistRLFHypotheses.md` and `M4M5TheoremBoundary.md`. | “The remaining global Gaussian derivative, divergence, and compression conditions are isolated explicitly.” | Ambrosio--Figalli is instantiated; a deterministic RLF or compression bound exists. |
| Generator and selection | `RadialTwistGeneratorSelectionBoundary.lean` proves a planar Gaussian calibration and a countermodel; `M6GeneratorSelectionDependencyBoundary.md` gives the promotion gate. | “A planar calibration shows that an infinitesimal descent calculation alone cannot establish finite-update descent.” | Nonlinear generator, nonlinear dissipation, semigroup, or Brenier-selection theorem. |

## What can be submitted

The fixed-positive-refresh/preterminal result can be included as a precisely
qualified proposition or formalization appendix **only if** the manuscript
states its external AGS step, fixed parameter regime, reference measures, and
almost-everywhere qualifiers. The present record does not establish that this
proposition is new or sufficient for a standalone pure-mathematics paper.

No submission may claim a zero-refresh limit, deterministic RLF, nonlinear
generator, or Brenier selection. Those claims require the exact M4/M5/M6
closures in [`todo.json`](todo.json), followed by a fresh theorem-level
comparison in [`THEOREM_LEVEL_PRIOR_ART_GATE.md`](THEOREM_LEVEL_PRIOR_ART_GATE.md).

## Reading order

1. [`M4M5TheoremBoundary.md`](M4M5TheoremBoundary.md) for the exact
   quantifiers, current limits, and required closure arguments.
2. [`RadialTwistDynamicPlanBoundary.md`](RadialTwistDynamicPlanBoundary.md)
   for the AGS hypothesis/application boundary.
3. [`RadialTwistRLFHypotheses.md`](RadialTwistRLFHypotheses.md) for the
   uninstantiated Gaussian RLF criterion.
4. [`M6GeneratorSelectionDependencyBoundary.md`](M6GeneratorSelectionDependencyBoundary.md)
   for the generator/selection dependency gate.
5. [`THEOREM_LEVEL_PRIOR_ART_GATE.md`](THEOREM_LEVEL_PRIOR_ART_GATE.md) for
   the source-level comparison; `unresolved` there never means novel.
