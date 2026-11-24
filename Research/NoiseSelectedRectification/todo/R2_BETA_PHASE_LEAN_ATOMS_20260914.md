# R2 beta log-tail Lean algebra atoms

Status: **Lean-checked restricted algebra.**  This record covers exact
parameter and constant manipulations used in
`R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`.  It does **not** formalize an
integral estimate, a cutoff-root existence/uniqueness argument, an
asymptotic law, total-variation convergence, or a novelty claim.

## Scope and interface

Source: `R2BetaLogTailLeanAtoms.lean`.

The module defines

```text
kappa(alpha) = 1/2 - alpha,
cutoffEquation(alpha,L,T) = T - 2 alpha log(1+T) - 2L.
```

It proves the following exact statements.

| Lean declaration | mathematical content |
| --- | --- |
| `integrable_iff_kappa_negative` | `alpha > 1/2` iff `kappa(alpha) < 0` |
| `critical_iff_kappa_zero` | `alpha = 1/2` iff `kappa(alpha)=0` |
| `nonintegrable_iff_kappa_positive` | `alpha < 1/2` iff `kappa(alpha)>0` |
| `kappa_add_alpha`, `twice_kappa` | exact exponent bookkeeping identities |
| `alpha_zero_cutoff_iff` | for `alpha=0`, the cutoff equation is equivalent to `T=2L` |
| `critical_cutoffEquation` | for `alpha=1/2`, the literal equation is `T-log(1+T)=2L` |
| `alpha_zero_evidence_constant` | `sqrt(2)/((1/2)sqrt(2*pi))=2/sqrt(pi)` |
| `density_exponent_from_kappa` | square-coordinate exponent converts to `2*kappa-1=-2alpha` in the `X` coordinate |

The last identity is deliberately phrased after correcting an initially
tempting but false statement: `kappa-1` is the exponent for `X^2/T`, while
the density in the signed `X/sqrt(T)` coordinate has exponent
`2*kappa-1`.

## Deliberate boundary

The analytic note uses monotonicity of the cutoff function on its relevant
positive domain to select a root.  No derivative/monotonicity or root
existence theorem was included here: those facts have not been separately
formalized and therefore remain analysis-proof evidence only.  In
particular, this module cannot establish formulas (7)--(15) in the phase
note or their TV conclusions.

## Verification

Run from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R2BetaLogTailLeanAtoms.lean
```

Fresh replay on 2026-09-14: passed. The printed axiom reports for representative
theorems contain only the accepted Lean boundary:

```text
propext, Classical.choice, Quot.sound
```

No `sorryAx`, custom axiom, or integral-asymptotic theorem is present.
