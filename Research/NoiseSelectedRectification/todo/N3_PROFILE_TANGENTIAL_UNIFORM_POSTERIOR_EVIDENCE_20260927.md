# Actual periodic-profile posterior: tangential uniform first variation

The proved Lean theorem is
`VPSP.N3ProfileTangentialUniformPosterior20260927.profileClassPhysicalPosterior_tangential_uniform_firstVariation`
in `N3ProfileTangentialUniformPosterior20260927.lean`. For every periodic simple-root profile and every `η > 0`, it supplies one eventual neighborhood of positive `ε → 0` on which the following error is `< η` for **every** continuous `φ : ℝ → ℝ` whose physical extension `z ↦ φ(z.1)` satisfies `IsUnitBoundedLipschitz`:

\[
\left|\frac{\mathbb E_{\Pi_\varepsilon}[\varphi(S)]-N_\varphi/L}{\varepsilon}
-\left(\frac{B_\varphi}{L}-\frac{A N_\varphi}{L^2}\right)\right|<\eta.
\]

Here `Π_ε` is the **actual whole-plane Gaussian-prior posterior** defined by `profileClassPhysicalPosteriorExpectation`; `L = profileSheetFirstCoefficient profile > 0`; `A = ∑' i : RootLabel profile, isolatedCellCoefficient profile i`; `N_φ = sheetWeightedCoefficient profile (z ↦ φ(z.1))`; and `B_φ = rootWeightedCoefficient profile (z ↦ φ(z.1))`. The test condition is the physical unit bounded-Lipschitz definition, `(∀ z, ‖φ(z.1)‖ ≤ 1) ∧ LipschitzWith 1 (z ↦ φ(z.1))`. It is a tangential test class because each observable ignores the normal coordinate.

The independent analytic core is `tangential_physicalNumerator_uniform_twoTerm`: after division by `ε²`, the **actual** normalized whole-plane numerator minus `ε N_φ + ε² B_φ` tends to zero with one threshold for the entire test class. Its proof uses the exact sheet/root/cemetery partition. The sheet error is controlled by `profileSheetDifferenceQuotient_tangential_uniform`, which comes from physical `L¹` convergence and odd cancellation; the literal root-union term is controlled by `exists_literal_root_union_uniformBL_secondOrder_limit` with a common root radius; and the physical cemetery is controlled by `profileClassPhysicalCemetery_uniform_secondOrder`. The normalization step uses the genuine scalar evidence expansion `profileClassFullEvidence_unconditional_twoTerm`, the first-order evidence limit, the common test-independent coefficient bound, and `posterior_firstVariation_error_identity` / `posterior_firstVariation_error_bound`.

This theorem does **not** claim a uniform first correction over all bounded-continuous tangential tests. It also does not claim total-variation convergence for tangential or ambient posterior laws. Individual bounded-continuous tangential first variations remain available in `profileClassPhysicalPosterior_tangential_firstVariation`; their eventual thresholds may depend on the test.

Verification: `lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N3ProfileTangentialUniformPosterior20260927.olean Research/NoiseSelectedRectification/N3ProfileTangentialUniformPosterior20260927.lean` succeeded. `#print axioms` for both new public theorems reports only `propext`, `Classical.choice`, and `Quot.sound`; there are no admitted proof gaps.
