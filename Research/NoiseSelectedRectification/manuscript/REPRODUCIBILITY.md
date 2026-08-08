# Reproducibility supplement

This supplement separates the analytic theorem from the Lean-supported
algebraic and measure-theoretic claims.

## Claim map

| Claim | Primary evidence |
| --- | --- |
| Nonperiodic uniformly-separated profile theorem and (O(\varepsilon)) isolated mass | `../P1_UNIFORMLY_SEPARATED_PROFILE_THEOREM.md` (analytic theorem map) |
| Periodic profile as a preserved special realization | `../P2_PERIODIC_PROFILE_BL_PROOF.md`, `../P1_PERIODIC_PROFILE_GEOMETRY_PROOF.md` |
| Derived F-side normal algebra, exact fibre split, root separation and literal exterior-gap interface | `../P1UniformlySeparatedCleanFibreClass.lean` |
| Sharpness: smooth locally regular roots need not yield tight posterior laws | `../P3_SHARPNESS_AND_COMPARATOR_CLOSURE.md` |
| Variable-Jacobian noncompact posterior law with exact residual-normal chart | `../P1VariableJacobianPosteriorLaw.lean` |
| Derivative-linked physical-atlas bridge: true `sqrt(det(DF DF*))` scales and intrinsic global tail | `../P1DerivativeLinkedPhysicalAtlasBridge.lean` |
| Conditional posterior-law assembly from a certified physical atlas | `../P1CertifiedPhysicalAtlasTheorem.lean` |
| Realised radial complexity positive/negative pair | `../P1RadialComplexityDichotomy.lean` |
| Fixed-positive-refresh radial-twist terminal field limit | `../RadialTwistFullFixedCentreLimit.lean` |
| Statement-level novelty/comparator boundary for the expanded theorem | `../P4_NONPERIODIC_THEOREM_COMPARATOR.md` |
| Exact residual algebra, density/normalization objects, selected COV/DCT interfaces, and sharpness-measure construction | Lean sources listed below |

## Lean commands

Run from `docs/formal_architecture_lean4`:

```bash
lake build FlowAArchitectureProofs
lake env lean scripts/NSRTrustedBoundary.lean
```

The second command checks transitive dependencies in the loaded `VPSP`
namespace and rejects `sorry`, user-declared axioms, and opaque declarations.
The accepted logical dependencies are Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`.

The submission-relevant entry points are:

```text
Research/NoiseSelectedRectification/P1PeriodicCleanFibreClass.lean
Research/NoiseSelectedRectification/P1PeriodicCleanFibrePhysicalCells.lean
Research/NoiseSelectedRectification/P1PeriodicProfileGeometry.lean
Research/NoiseSelectedRectification/P1UniformlySeparatedCleanFibreClass.lean
Research/NoiseSelectedRectification/P1DerivativeLinkedPhysicalAtlasBridge.lean
Research/NoiseSelectedRectification/P2PeriodicProfileSheetLaw.lean
Research/NoiseSelectedRectification/P2PeriodicPosteriorNormalization.lean
Research/NoiseSelectedRectification/P3PeriodicProfileSharpness.lean
Research/NoiseSelectedRectification/P1VariableJacobianPosteriorLaw.lean
Research/NoiseSelectedRectification/P1CertifiedPhysicalAtlasTheorem.lean
Research/NoiseSelectedRectification/P1RadialComplexityDichotomy.lean
Research/NoiseSelectedRectification/RadialTwistFullFixedCentreLimit.lean
```

Lean is a supplement.  It does not replace the analytic dominated-convergence,
Gaussian-integration, compactness, or bounded-Lipschitz arguments written in
the proof documents.  The variable-Jacobian, certified-atlas,
radial-complexity, and fixed-refresh entries are companion packages collected
in the supplementary material; they are not reproduced in the main
manuscript.  Their inclusion verifies the result inventory and scope boundary,
not a claim that they are all independent journal-level novelties.

## Manuscript builds

```bash
python3 -m pip install 'matplotlib>=3.7'
python3 figures/build_fibre_selection_figure.py --language en
python3 figures/build_fibre_selection_figure.py --language zh

cd Research/NoiseSelectedRectification/manuscript/en
pdflatex -interaction=nonstopmode -halt-on-error main.tex

cd ../zh
xelatex -interaction=nonstopmode -halt-on-error main.tex
```

The English figure uses the standard Matplotlib font stack.  The Chinese
review figure additionally requires Noto Sans CJK SC (install the relevant
system Noto CJK font package first).  The `figures/` PDFs and SVGs are
generated artifacts, not independent manuscript sources.

The English source is the submission-facing manuscript.  The Chinese source
is a synchronized technical companion and is not a second submission.
