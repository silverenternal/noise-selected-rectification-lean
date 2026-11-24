# Route-A certified theorem and comparator/source gate (2026-09-26)

## Scope decision

This record concerns only the second-stage Route-A convergence path.  The
existing files under `manuscript/submission_package/` describe the preceding
uniformly-separated-profile/JMAA-stage theorem and are not evidence for the
current N1--N6 completion or novelty count.  They are retained as archival
material; no statement in that manuscript is silently promoted to the
certified-transport theorem below.

## Shortest theorem that can be closed without a generic coarea theorem

The smallest honest publishable target is a **certificate-relative actual
posterior observable theorem**.  Let `(s_i : Set Source)` be a measurable
allocation and let `f_i : Source -> Physical` be measurable embeddings.  The
theorem assumes, for every allocated cell (with one common finite constant
`C`),

```
ν_i ≤ C • Measure.map f_i μ,
```

where `ν_i` is the declared physical cell measure.  It also assumes the
literal actual posterior reassembly

```
fullNumerator ε = Σ' i, chartNumerator ε i + numeratorComplement ε
```

eventually for positive small `ε`, a summable nonnegative majorant for the
chart observables, convergence of every fixed-cell chart contribution, a
vanishing literal complement, and an independently calibrated denominator
converging to a nonzero limit.  For every bounded-Lipschitz test observable,
the conclusion is

```
fullNumerator ε / fullDenominator ε
  -> (Σ' i, chartNumeratorLimit i) / denominatorLimit.
```

The physical certificate supplies each cell's image integral through
`N2PhysicalImageIntegralDomination20260926`; the countable reassembly and
quotient are supplied by the existing `P1ActualPosteriorAssembly` consumers.
This is a theorem about the *literal* posterior numerator and denominator,
not a selected-core proxy.

The theorem is deliberately certificate-relative.  It does **not** claim that
F-side NSR geometry constructs the embeddings, the domination certificate,
the common majorant, the fixed-cell limits, or the reassembly.  Those are the
remaining Route-A instantiation obligations.  Consequently it does not close
`N1_GENERIC_PHYSICAL_COAREA`, `N2_EPSILON_PHYSICAL_TRANSPORT`,
`N2_COMMON_PHYSICAL_GQ_MAJORANT`, `N3_FIXED_CELL_PHYSICAL_CALLER`, or N6.

## Current proof/source status

| Gate | Current evidence | Decision |
|---|---|---|
| Map-side cell image integral | `N2PhysicalImageIntegralDomination20260926.lean` and its evidence file | closed as a conditional certificate |
| Source-null image adapter | `N2PhysicalImageNullFromEmbeddingAC20260926.lean` | closed as a conditional certificate |
| Actual countable numerator/ratio assembly | `P1ActualPosteriorAssembly.lean`, especially `actualCountablePosteriorObservable_tendsto` and the head/tail variants | closed as an analytic consumer with caller hypotheses |
| One-cell transport plus ratio | `N2N3CertifiedCellTransportRatio20260926.lean` | closed as a joined conditional interface |
| F-derived production of all cell certificates and common `G_q` | N2/N3 blocked interfaces | open |
| Exact Route-A theorem declaration with an instantiated physical allocation | no registered theorem yet | open |
| Comparator/source replay against that exact declaration | `P2_N0_COMPARATOR_MATRIX.md` is target-level only | open; do not reuse as N6 gate |
| Current second-stage manuscript section and bibliography | no Route-A manuscript package yet; existing submission package is archival | open |

## Comparator disposition

The N0 matrix remains a valid negative screen against the provisional generic
NSR-S target.  It is not a final Route-A source-priority result because its
rows do not cite the exact certificate-relative theorem declaration.  After
the Route-A declaration and manuscript section are registered, rerun all four
implication directions against that exact theorem, including the explicit
target-measure domination, reassembly, and denominator hypotheses.  No
historical-first or high-originality wording is licensed before that replay.

The expected result is a restricted comparison: regular graph/coarea,
finite-stratification, and isolated-maxima results may cover individual local
ingredients, but they do not supply the literal countable allocation and
certificate-relative actual posterior assembly as stated here.  This is a
scope decision pending source-level replay, not a priority claim.

## Shortest remaining work sequence

1. Register a named Route-A theorem that instantiates the above certificate
   contract for one explicit allocation (or one finite certified allocation),
   with a focused Lean replay and trusted-boundary entry.
2. Add the matching human-readable theorem/proof section and state every
   certificate as a hypothesis; retain the generic N6 blockers verbatim.
3. Rerun the comparator/source audit against the exact declaration, then run
   manuscript and reproducibility checks.  Promote Route-A only if all three
   artifacts agree; leave Route-B/N6 pending regardless.

This path is the shortest defensible convergence route.  It narrows the claim
to what can be checked while preserving the larger generic research problem.
