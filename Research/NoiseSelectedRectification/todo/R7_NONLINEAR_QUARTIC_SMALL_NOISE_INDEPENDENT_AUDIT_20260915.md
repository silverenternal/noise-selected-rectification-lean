# R7 nonlinear quartic small-noise independent audit — 2026-09-15

## Scope examined

This audit read the Lean statements and proofs in:

- `R7NonlinearQuarticPhaseCutoff.lean`;
- `R7NonlinearQuarticPhaseSmallNoise.lean`; and
- `R7NonlinearQuarticPhaseSmallNoiseBranches.lean`.

It also inspected the imported ratio interface
`R7FixedBranchCutoffStability.lean`, rebuilt the three modules, printed the
new repaired theorem, and replayed the transitive trusted-boundary checker.

## What the kernel-checked statements establish

For a literal scalar density
\[
  q_{b,c}(u)=\exp(-b u^2-c u^4),\qquad b>0,\ c\geq0,
\]
`integrable_quarticPhaseDensity` proves Lebesgue integrability and
`tendsto_quarticPhaseTail_zero` proves that its symmetric outside-tail tends
to zero.  Those hypotheses are sufficient: the nonnegative quartic term is
Gaussian-dominated.  `tendsto_integral_scaledQuarticPhaseDensity_quadratic`
then proves convergence of **unnormalised scalar Lebesgue integrals** for the
specific schedule \(\epsilon_n=(n+1)^{-1}\).  Finally,
`tendsto_scaledQuarticPositiveBranchProbability_quadratic` correctly proves
convergence of the displayed two-point normalized branch probability, with
positive prefactors and positive quadratic coefficients on both branches.

The pointwise density theorem intentionally has no sign hypotheses on `b,c`;
it is only a continuity statement.  The integral theorem supplies `b>0` and
`c>=0`, which are exactly where domination/integrability are needed.  This is
sound scope separation, not a defect.

## Repaired semantic defect

The original theorem
`tendsto_cutoffPositiveSignMass_quarticPhase` supplied raw `aPlus/aMinus` as
its limiting weights but supplied unweighted phase tails as remainders.  It is
a correct abstract statement of the imported algebra, but it did **not** by
itself justify its former prose claim that those weights were the “full
nonlinear phase masses”: the latter would instead be
\(a_\pm\int q_{b_\pm,c_\pm}\), and their remainders must be
\(-a_\pm\operatorname{tail}_{b_\pm,c_\pm}\).

The source now labels the old result as abstract and adds:

```lean
VPSP.R7NonlinearQuarticPhaseCutoff.quarticPhaseMass_pos
VPSP.R7NonlinearQuarticPhaseCutoff.tendsto_actualQuarticPhasePositiveBranchCutoff
```

The second theorem has exactly the phase-integral branch weights and matching
prefactor-weighted tails.  Its limiting ratio is therefore the normalized full
quartic-mass ratio stated in its Lean type.  This repair is local; it changes
neither any project gate nor the R7 status.

## Boundaries that remain open

- The cutoff result is an algebraic full-minus-tail ratio.  This module does
  not yet define a retained cutoff integral and prove its equality to
  `full integral - outside tail`; do not describe it as a formal COV/reassembly
  theorem.
- The small-noise result is convergence of scalar normalizing integrals and a
  two-atom branch probability.  It is not an \(L^1\) or total-variation theorem
  for the continuous densities, nor a posterior-TV result.
- The limit intentionally remains in terms of
  \(\int e^{-b_\pm u^2}\,du\).  No explicit square-root normalizer identity is
  proved in this chain.
- There is no bridge here from a manuscript phase, moving charts, a general
  matrix normal space, a non-product prior, or a global noncompact fibre.
  Thus this chain cannot certify the R7 manuscript claim or priority.

## Reproducible verification

Run from the repository root:

```sh
lake build Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseCutoff \\
  Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoise \\
  Research.NoiseSelectedRectification.R7NonlinearQuarticPhaseSmallNoiseBranches
lake env lean scripts/NSRTrustedBoundary.lean
git diff --check
```

This replay passed on 2026-09-15.  The trusted-boundary checker reported
`11795 VPSP declarations`; printed axioms for both repaired declarations were
only `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).
