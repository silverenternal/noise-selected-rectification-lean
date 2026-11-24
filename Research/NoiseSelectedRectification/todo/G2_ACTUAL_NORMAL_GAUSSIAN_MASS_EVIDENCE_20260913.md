# Actual raw normal Gaussian mass: completed

## Endpoint

`P2ActualNormalGaussianMass.exists_owned_tangentBall_actualNormalGaussian_mass data hclean howner alpha hx` derives `r > 0` such that every `t` in the closed tangent ball about `p0.snd` has:

- `z = Xi(toLp(p0.fst,t))` in the actual owned stratum;
- genuine integrability on the full raw normal space of `exp(-norm(D(actualRawResidual)(p0.fst,t)(u,0))^2/2)`;
- its exact integral equal to `(2*pi)^((normalRank x : Real)/2) * J_B(z) / data.normalGram(z)`, where `J_B` is the canonical normal Gram of the frozen projected residual derivative at z.

## Derivation and semantic checks

The derivative Gram precursor provides an owned open coordinate ball. Taking half its radius and using the exact WithLp distance of a point with zero normal displacement places the entire closed tangent ball inside that open coordinate ball. The endpoint retains actual stratum membership from the same witness.

The F canonical normal restriction and the projected-residual canonical normal restriction are injective by their definitions. Their normal Gram factors are therefore strictly positive, including rank zero. The proved Gram-ratio identity then implies the literal raw normal derivative has nonzero normDet, hence is injective. Applying the rectangular injective Gaussian integral theorem gives the exact reciprocal-Gram factor; elementary reciprocal simplification yields the displayed ratio. Its power uses the source normal space at x, definitionally `data.normalRank x`; no ambient dimension or tangent dimension is substituted.

The integrability result comes directly from the proved injective linear Gaussian theorem. No user axiom, positivity hypothesis, injectivity hypothesis, chart agreement hypothesis, or derivative identity is supplied at the final endpoint beyond F-side clean geometry, ownership, and stratum membership.

This node evaluates the full normal integral only. It does not integrate over the tangent ball, cancel the live Jacobian with J_B, identify intrinsic Hausdorff measure, or establish global summability.

## Validation

Focused Lean compilation succeeds with only `propext`, `Classical.choice`, and `Quot.sound`. The check log is `G2_ACTUAL_NORMAL_GAUSSIAN_MASS_CHECK_20260913.log`; normal-path `.olean` and `.ilean` are generated for integration. `git diff --check` passes. Dependency sources, ledgers, and build roots were not changed.
