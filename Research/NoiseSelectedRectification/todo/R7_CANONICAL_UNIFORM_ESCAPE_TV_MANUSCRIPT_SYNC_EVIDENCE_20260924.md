# R7 canonical uniform escape TV — manuscript synchronization evidence

**Date:** 2026-09-24  
**Manuscript:** `manuscript/r2_beta_phase/log_tail_main.tex`  
**Disposition:** synchronized to the registered canonical theorem; no priority,
journal-tier, or submission claim.

## Literal theorem audited

The source artifact
`R7CanonicalUniformEscapeTVLimit20260924.lean` proves, for

```text
L_n = ((n+1 : Nat) : Real),
T_n = criticalRootSequence (n+1),
A_n = log (1 + T_n),
beta = 1/2,
```

that the actual normalized scalar Gaussian-product posterior, first mapped by
the literal physical-to-tagged map and then by the sign/logarithmic escape map,
converges to the fair-sign uniform interval law in the supremum over measurable
event discrepancies.

The audited chain is:

1. `criticalRootSequence_spec` and the manuscript-cutoff alignment identify
   the exact critical root and escape scale.
2. `ae_tendsto_selectedCriticalRoots_fullEscapeReferenceDensity_toReal_uniform`
   gives the almost-everywhere density limit on the fixed positive
   counting--Lebesgue reference.
3. Exact probability-density certificates supply nonnegativity,
   integrability, and mass one.
4. `tendsto_selectedCriticalRoots_fullEscapeDensity_l1_uniform_zero` applies
   the formal Scheffe middleware.
5. `actualFullToUniformSetwiseTV_eq_densityTV` is the exact same-parameter
   half-`L1`/measurable-event-supremum identity.
6. `tendsto_selectedCriticalRoots_actualFullToUniformSetwiseTV_zero` closes the
   actual-posterior endpoint.

No selected-head candidate is substituted for the full posterior, and the
maps, measures, parameters, scale, and successor index remain literal across
the chain.

## Manuscript changes

- The reproducibility paragraph now records the kernel-checked critical
  canonical endpoint instead of saying that Lean proves no cutoff asymptotic
  or total-variation result.
- Appendix D distinguishes the formalized successor-indexed critical endpoint
  from the still unformalized all-real-`L`, subcritical, supercritical, and
  unrelated extension claims.
- Appendix E records the exact root/density/Scheffe/setwise-TV chain and its
  restriction to `L_n=n+1`.
- The trust-boundary replay count and dated coverage snapshot were updated to
  the latest registered replay reported by the execution ledger.

The prose does not assert priority, novelty, journal quartile, or submission
readiness.

## PDF verification

From `manuscript/r2_beta_phase`:

```text
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
```

Both passes exited zero after the final edit.  The final log contains no
LaTeX warning, undefined-reference, overfull-box, underfull-box, or fatal-error
diagnostic.  (The string `infwarerr` occurs once only as a loaded package
name.)

`pdfinfo` reports a 25-page A4 PDF.  `pdffonts` reports every listed font
as embedded and subsetted.

The synchronized appendix cites the registered replay snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_uniform_tv_closure.json`, which exists
in the TODO directory and records the same 15,267-declaration replay.

The focused command

```text
lake build \
  Research.NoiseSelectedRectification.R7CanonicalUniformEscapeTVLimit20260924
```

also passed after synchronization (8,937 jobs).  The three printed endpoint
theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
