# G1 Léger--Vialard source audit (2026-09-12)

This is a theorem-scope audit, not a priority claim.

## Source identity

- F. Léger and F.-X. Vialard, *A geometric Laplace method*, arXiv:2212.04376v1; journal reference Pure Appl. Analysis 5 (2023), 1041--1080.
- arXiv source archive: `https://export.arxiv.org/src/2212.04376`.
- Downloaded source SHA-256: `68adb9bff18f81270e712ed68e7213d94f9e558421689a6f36c6a889201b7188`.

## Theorem-level scope checked

`geometric_laplace.tex` Assumption `XYu` requires open domains, a nonnegative
function, a zero set `Sigma` that is the graph of a `C^3` diffeomorphism,
a uniform ball around each graph point, `C^6` regularity on that tube, and a
uniform quadratic lower bound. Theorem `laplace` then assumes a regularity
class for the density and supplies a quantified geometric Laplace expansion
for integration in the product setting. The introduction states the same
single smooth graph/diffeomorphism regime informally.

## Four implication checks against NSR-S

1. **NSR-S implies Léger--Vialard hypotheses: no in general.** NSR-S permits
   countably many strata, noncompact fibres, and variable codimension rather
   than one global graph diffeomorphism.
2. **Léger--Vialard hypotheses imply NSR-S hypotheses: no.** A supplied global
   graph, tube, and quadratic lower bound do not derive NSR-S physical
   allocation, countable budget, or intrinsic `G_q` tail control.
3. **Léger--Vialard conclusion implies NSR-S posterior law: no.** Their result
   is a geometric integral expansion in a single graph product setting, not an
   ambient variable-codimension bounded-Lipschitz posterior mixture.
4. **NSR-S conclusion implies Léger--Vialard conclusion: no in general.** NSR-S
   does not assume the single graph/diffeomorphism and uniform tube hypotheses.

## G1 consequence

This source confirms Léger--Vialard as a local/global-graph benchmark. It does
not close the intrinsic `G_q` non-equivalence proof; G1-1 and G1-2 remain
`in_progress`.
