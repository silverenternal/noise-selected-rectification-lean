# QTDS Lean Online Resource 1 — claim coverage and limits

**Status: source archive clean-build verified; Lean-workstream-owner and author approval still required.** This package is intended to accompany *Preimage Selection and Parabolic Dynamics on a Noncompact Hitting Layer* as Online Resource 1. It is supporting formal evidence, not a formalization of the complete paper.

## Frozen source state and candidate structure

- Lean source commit: `690d2458396f120725b139c5a317c2731fa7aecf` (2026-08-18); tree: `f5db5623511e0b235968620bc4e272ff769d5159`.
- Toolchain: `leanprover/lean4:v4.32.1`.
- The candidate ZIP is an isolated Lake project containing 11 direct manuscript-facing entry points and their 95-module project-local import closure, plus a focused Lake configuration, pinned dependency manifest, module map, README, and `scripts/QTDSCompanionTrustedBoundary.lean`.
- The package does not vendor Lean or Mathlib; Lake resolves the pinned dependency revisions from the manifest.

## Selected direct modules

1. `P1UniformlySeparatedCleanFibreClass.lean`
2. `P2StrictProfileTubeGeometry.lean`
3. `P2ProfileRootCountability.lean`
4. `P2ProfileLiteralComplementGap.lean`
5. `P2ProfileSheetDerivative.lean`
6. `P2ProfileGaussianDensity.lean`
7. `P2ProfileIsolatedTubeMass.lean`
8. `P2ProfileSheetEvidence.lean`
9. `P2ProfileFullEvidence.lean`
10. `P2ProfilePosteriorMeasure.lean`
11. `P2ProfileRootPosteriorRemainder.lean`

The modules support checks of exact fibre/residual identities, root separation/countability and Gaussian packing, physical tube interfaces, selected sheet/root evidence, and posterior weak/bounded-Lipschitz interfaces. Read each theorem statement; a shared lemma or interface is not interchangeable with the complete paper proof.

## Exact differences and exclusions

- The complement-gap module proves a positive bound outside its Lean-defined union (a wide strip and root tubes). The manuscript's sharper displayed constant `e_rho=min{rho^4,(1-rho)^2 eta^2}` and narrower strip `S_rho=R x (-rho,rho)` are not identical theorem statements.
- The isolated-tube bound uses the Lean constant `isolatedGaussianMassConstant c rho`, not the manuscript's displayed `C_g=e^{rho^2/2}/a`.
- The Lean full-evidence calculation uses an unnormalized Gaussian density; the manuscript uses a normalized standard Gaussian, producing a common `2*pi` factor difference in the full evidence limit. The normalized posterior law is unchanged by a common factor.
- The derivative module proves selected derivative, surjectivity, and normal-Gram identities, but not every displayed Jacobian equality in the manuscript's notation.
- Component modules choose radii separately or by minima; do not claim they establish a single common radius for every manuscript estimate unless a specific bridge proves that.
- The archive does **not** formalize the global dominated-convergence/integration argument, the exact basin, local stability, parabolic parity or path laws, the crossover, or entrance-time laws.
- The source baseline predates the current QTDS dynamical manuscript; it must not be presented as formal verification of results added after that frozen commit.

## Scoped trust-boundary check

The included checker examines imported `VPSP` declarations for the selected entry points and accepts only `propext`, `Classical.choice`, and `Quot.sound`. On the 2026-10-23 fresh-extraction replay it checked 2,369 declarations. Complete output is saved in the package-level `verification/trusted_boundary.log`. This scoped result is not the separate full-project audit and must not be described as a full-project trust audit.

## Reproduction

From a clean extraction, with Lean 4.32.1 installed and network access for the locked Mathlib dependencies:

```sh
lake build
lake env lean scripts/QTDSCompanionTrustedBoundary.lean
```

The 2026-10-23 build passed all 95 project modules (8,750 Lake jobs) after extracting the exact archive and verifying every cached dependency SHA/revision against its manifest. The source was freshly extracted; only the dependency cache was reused. Complete output is saved in the package-level `verification/lean_build.log`. The Lean-workstream owner must still review and sign off this exact archive and its stated coverage limits before upload.
