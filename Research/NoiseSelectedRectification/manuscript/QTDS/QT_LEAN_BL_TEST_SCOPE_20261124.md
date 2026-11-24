# QTDS Lean companion: bounded-Lipschitz quantifier boundary

2026-11-24. Scope: frozen `QTDS_Online_Resource_1_Lean_Source_Candidate.zip`,
SHA-256 `ee2b47cde0587a6319fffcae3b510f1aedbe3e81f7d0b9d92ffc3b6bb927278d`.
This source-level model-assisted inspection is not an independent human
review, a new checker run, or an author/Lean-owner sign-off.

## What the archived declarations state

- `Research/NoiseSelectedRectification/P2ProfileSheetEvidence.lean:196–218`,
  `profileSheetRescaledDensity_integral_tendsto`, takes a
  `UniformlySeparatedSimpleRootProfile` and proves, as `epsilon` tends to
  zero **from above**, convergence of the integral of its rescaled sheet
  density to the integral of its rescaled limit density. Its proof invokes
  dominated convergence. The kernel and limit are over `R × R` in the
  archive's conventions.
- `P2ProfileFullEvidence.lean:25–48`,
  `fullProfileEvidence_scaled_tendsto`, with the same profile parameter and
  right-sided filter, proves convergence of inverse-epsilon times the
  whole-space integral of `profileDensity` to a **two-dimensional**
  rescaled-sheet integral. The ambient Gaussian in
  `P2ProfileGaussianDensity.lean:26–38` is unnormalized; comparison with the
  manuscript's normalized prior must account for the common factor `2π`.
- `P2ProfilePosteriorMeasure.lean:224–233` proves convergence for each fixed
  continuous test with an explicit finite bound, to the integral against the
  named ambient sheet law. The next declaration at lines 236–240 proves the
  archive's `BoundedLipschitzConverges` predicate for the posterior law.
  `P1StratifiedTaggedPosteriorLaw.lean:111–115` **defines** this predicate as
  `∀ test, IsUnitBoundedLipschitz test → Tendsto (integral against law ε)
  ...`; the test is fixed outside the limit. Its stated type does not define
  a supremum over all unit bounded-Lipschitz tests or assert convergence of
  such a supremum directly.

The cited declarations use `UniformlySeparatedSimpleRootProfile` as their
actual hypothesis, not arbitrary continuous `g` or an implicitly chosen
chart. `P1UniformlySeparatedCleanFibreClass.lean:30–43` requires `C³`, a
nonempty exact zero set, and shared positive separation, coercivity, radius
and exterior-gap witnesses. The archived root tube radius, physical strip,
constants and Gaussian normalization have their own conventions; equality
with every manuscript display must not be silently inferred.

## Interpretation and wording

For probability measures on the appropriate Polish space, the standard
mathematical relationship between bounded-continuous-test weak convergence
and a bounded-Lipschitz metric can be invoked with its hypotheses. **This
inspection does not identify a declaration in the archived entry-point files
that defines the supremum metric and proves that equivalence.** A textual
search of the archived project sources for bounded-Lipschitz distance,
Fortet, Dudley and Prokhorov did not establish such a declaration; that is a
search limit, not proof that none can be derived from imports.

The manuscript's mathematical theorem states its own bounded-Lipschitz
conclusion and gives the mathematical reasoning from weak convergence; the
quantifier finding above **does not refute or alter that theorem**. It limits
what may be described as directly checked in the companion. A cautious
supplement description is:

> The companion checks selected dominated-convergence and whole-space
> evidence results and convergence of its posterior integrals against each
> fixed bounded continuous, in particular fixed unit bounded-Lipschitz,
> test, in the archive's stated conventions. It does not claim a verbatim
> formalization of every article formula or of the basin, scalar capture,
> branch criterion, parameter-window, or orbit and entrance-time results.

Do not describe the archived `BoundedLipschitzConverges` type itself as a
supremum-distance definition. Whether to relate it to a metric theorem, and
how to align any replacement companion README and coverage note with the
article, requires appropriate mathematical review and final owner approval.
The original frozen ZIP remains unchanged and its identity and historical
limitations must be preserved.
