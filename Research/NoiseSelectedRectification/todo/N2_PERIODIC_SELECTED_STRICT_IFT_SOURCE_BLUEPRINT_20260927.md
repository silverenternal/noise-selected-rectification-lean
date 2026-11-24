# Literal periodic selected strict-IFT source audit (2026-09-27)

Status: `in_progress`; objective is an implementation reduction and an exact uniform-radius interface, not an unconditional certificate.

## Predecessors and target

The actual periodic sheet and isolated-root canonical sources are `rankSelectedOrthogonalProductChart periodicPlaneForward ... base`. This chart unfolds to `orthogonalSubmersionData ... .toOpenPartialHomeomorph`. Mathlib's constructor selects its source as `Classical.choose hf.approximates_deriv_on_open_nhds`. The existing generic reduction is in `G2_2StrictIFTSelectedSourceImplementationAudit20260924.lean`; the periodic F/derivative symmetry is in `N2PeriodicFullCertificateEquivariance20260927.lean`.

Prove, for each periodic sheet centre and isolated root, a definitional equality from that **literal selected source** to the chosen approximating neighborhood of the corresponding `ImplicitFunctionData.hasStrictFDerivAt`. Then express uniform interior radius as the precise quantified inclusion of fixed-radius balls into these chosen sets. This is the smallest source-only prerequisite for a uniform full-grid certificate.

## Atomic route

1. Introduce the actual periodic `ImplicitFunctionData` at each base via `orthogonalSubmersionData (derivativeRangeResidual periodicPlaneForward base) ...` with its concrete submersion proof.
2. Unfold the project chart and Mathlib constructor until its source is definitionally the chosen approximating neighborhood; verify with `rfl` or the existing implementation audit theorem.
3. Prove each chosen source is open and contains its centre by `Classical.choose_spec`. These facts alone do not control a common radius; the checked shrinking-source countermodel in `N2PeriodicFullCertificateEquivariance20260927.lean` demonstrates the quantifier gap.
4. If a shared radius can be extracted from the actual chosen term using only its implementation and the two-periodic F data, prove it. Otherwise stop at the exact choice-level inclusion gap; do not substitute an explicit affine/quantitative IFT source.

## Failure gate

`∀ base, ∃ radius(base)>0` must not be rewritten as `∃ radius>0, ∀ base`. Equality of the raw coordinate functions or their germs does not imply equality of the selected `Classical.choose` sets. A conditional selected-source transport theorem remains conditional until its quantified source inclusion is proved for this literal chosen term.

## Checked implementation atom and result

`N2PeriodicSelectedStrictIFTSource20260927.lean` proves by definitional equality that, at **every actual periodic Plane base**, the selected `rankSelectedOrthogonalProductChart.source` equals the `Classical.choose` approximating neighborhood of the literal periodic `ImplicitFunctionData.hasStrictFDerivAt`. This applies to both sheet and isolated-root bases by specialization. It also proves from `Classical.choose_spec` that each chosen source is open and contains its base, hence each has some positive base-dependent ball. Finally, a Lean theorem shows that a single complete reciprocal-grid certificate index at every literal fibre point would force a uniform ball in these specific chosen sources.

The exact remaining statement is `HasPeriodicSelectedStrictIFTUniformSourceRadius N` for some `N`, or a weaker source transport sufficient to cover the low-residual physical bands. Mathlib selects the neighborhood through the existential proof `hf.approximates_deriv_on_open_nhds`; the selected set is not the explicit periodic physical tube. The `choose_spec` proposition establishes local membership, openness, and an approximation inequality on the chosen set. It does not identify chosen sets at shifted bases or give a lower radius. In particular, the checked two-periodic F/derivative identities do not rewrite the distinct `Classical.choose` terms. The shrinking-source Lean countermodel from the preceding atom shows why pointwise openness and periodic coordinate formulas do not imply a common radius. This is an implementation-level proof gap; it does not establish that the actual chosen source lacks uniform radius.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedStrictIFTSource20260927.lean` exits 0. All four printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
