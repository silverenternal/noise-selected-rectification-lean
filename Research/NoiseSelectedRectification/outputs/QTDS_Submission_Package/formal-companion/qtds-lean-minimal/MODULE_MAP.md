# QTDS Lean core — module map and claim boundary

## Package identity

- Module: `QTDSLeanCore.lean` (one Lean module; no project-specific imports).
- Frozen mathematical source: `Research/NoiseSelectedRectification/P1UniformlySeparatedCleanFibreClass.lean` at commit `690d2458396f120725b139c5a317c2731fa7aecf` (2026-08-18), before the QTDS cutoff.
- Derived submission copy: proof terms, definitions, structure fields, and theorem statements are retained; only namespace, module metadata/docstrings, and unused helper lemmas were adjusted for this stand-alone QTDS resource. `PROVENANCE.md` records the source and hashes.
- Lean: `leanprover/lean4:v4.32.1`.
- Direct imports: `Mathlib.Analysis.Calculus.Deriv.Basic`, `Mathlib.Analysis.Calculus.ContDiff.Defs` only.

## Formalized declarations

`QTDSLeanCore.UniformlySeparatedSimpleRootProfile` records the manuscript-side map hypotheses: a `C^3` profile, a nonempty exact root set, a root predicate, uniform root separation, a local coercivity bound, and a positive exterior residual bound, all sharing the specified radius where applicable. The structure **assumes** these facts; it does not show any profile satisfies them. `contDiff_three` and `roots_nonempty` are present to match the article contract but are unused by the algebraic proofs.

The module proves:

1. `forward_sheet_normal_form` — exact vector residual formula on the sheet.
2. `energy_on_sheet` — exact squared-residual identity on the sheet.
3. `sheet_energy_lower_bound` — for `|h| ≤ 1/2`, energy is at least `h^2/4`.
4. `forward_isolated_normal_form` — exact vector residual formula in isolated-root coordinates.
5. `energy_at_isolated` — exact squared-residual identity in those coordinates.
6. `isolated_energy_lower_of_local_coercivity` — an isolated-tube quadratic lower bound, conditional on the displayed pointwise coercivity premise and `|v| ≤ δ ≤ 1/2`.
7. `forward_eq_zero_iff` — the exact zero-fibre decomposition into the explicitly defined sheet and isolated-fibre sets.

No theorem here proves a derivative rank, codimension statement, tube disjointness, countable packing/summability, the exterior energy gap for `F_g`, Gaussian integral asymptotics, any posterior convergence, or a concrete profile instantiation. In particular, `exists_root_separation`, `exists_uniform_physical_geometry`, and `exists_literal_exterior_gap` from the original source were omitted because they merely project assumptions and might misleadingly look like derived results.

## Manuscript correspondence

This module can be cited as an algebraic check of the fibre split and energy identities used in the geometry proof (main manuscript §2 and §4). It does not formally verify the global selection theorem, sheet/root integral estimates, normalized limiting law, basin, parabolic limits, crossover, or entrance laws. The article's analytic proofs remain the proof of those results.

The local coercivity theorem's formal conclusion is `(1-δ)^2 * (c^2*u^2+v^2) ≤ energy`. The manuscript's convenient corollary with `min(c^2,1)` follows by one elementary inequality but is **not** a theorem statement in this module. The positive residual gap is encoded as a profile assumption; no squared-energy gap constant is derived here.

## Reproduce

From this directory, in a clean Lean 4.32.1 environment with network/cache access to the pinned Mathlib revision:

```bash
lake build QTDSLeanCore
lake env lean scripts/QTDSCoreTrustedBoundary.lean
```

The trust checker inspects declarations under the `QTDSLeanCore` namespace and accepts only `propext`, `Classical.choice`, and `Quot.sound`. Do not substitute the repository-wide `NSRTrustedBoundary.lean`; it covers unrelated projects and theorem families and is deliberately not part of this QTDS-only package.
