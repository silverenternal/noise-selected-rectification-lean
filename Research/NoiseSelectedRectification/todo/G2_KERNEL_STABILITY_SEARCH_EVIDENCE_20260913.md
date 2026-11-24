# Lean proof search applied to the G2 kernel-stability gap

## Mathematical result

`P2KernelStabilitySearch.lean` proves that the smooth map
`f(x,y) = x + y²` has derivative rank one at every point, while the kernels
at `(0,0)` and `(-1,1)` differ. Both points belong to the same zero fibre.
The derivative is `(u,v) ↦ u + 2yv`; `(0,1)` is in the first kernel and not
the second. Thus constant rank, even along a single fibre, does not imply
the equality-of-kernels premise used by
`P2LiveNormalGramContinuity.continuousOn_liveNormalGramFactor_of_kernel_eq`.

This is not a counterexample to normal-Gram continuity or to a varying-kernel
normal trivialization. It supplies a concrete reason to construct such a
trivialization rather than infer equality of kernels from rank alone. G2's
general geometric conclusion remains open.

Blueprint: `todo/G2_KERNEL_STABILITY_SEARCH_BLUEPRINT_20260913.md`.
The final source exports actual `fderiv` results, not merely a proposed
linear-map formula: `actual_fderiv_rank_one` and
`actual_fderiv_kernels_differ_on_fibre`.

## Sources actually retrieved

Source bodies, URLs, HTTP statuses and SHA-256 hashes are saved in
`output/lean_automation_kernel_20260913/sources_manifest.json`.

- Tao, *A slightly longer Lean 4 proof tour*,
  `https://terrytao.wordpress.com/2023/12/05/a-slightly-longer-lean-4-proof-tour/`
  returned HTTP 200. The author describes writing a human-readable blueprint
  before Lean, then splitting the proof into local steps. We used that
  workflow to specify the failed implication and an explicit counterexample
  before writing the declarations.
- Lean's official tactic reference,
  `https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/`,
  returned HTTP 200. Search suggestions are candidate proof terms, which
  must be checked in the actual imported environment.
- Mathlib's own `Mathlib/Tactic/FunProp.lean` on its official GitHub repository
  returned HTTP 200. Its documentation explains decomposition into elementary
  functions and registered function-property lemmas, and lists `ContDiff`
  among supported properties. This is the tool that discharged smoothness
  of the polynomial map here.
- The attempted old `Mathlib/Tactic/LibrarySearch.lean` URL returned HTTP 404.
  That saved response is not treated as documentation. The experiment uses
  the installed `exact?` tactic, not an assumed module at that old path.

No large external model or new proof framework was installed.

## Reproducible experiment

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/output/lean_automation_kernel_20260913/Search.lean
lake env lean Research/NoiseSelectedRectification/P2KernelStabilitySearch.lean
```

The saved `Search.lean` keeps the original `exact?` experiment. In the context
`h : HasFDerivAt energyCoordinate (derivative p) p`, the target is
`fderiv ℝ energyCoordinate p = derivative p`. Search returned:

```text
Try this:
  [apply] exact HasFDerivAt.fderiv h
```

`search_check.log` records the successful experiment. The final module
replaces this search with that exact explicit proof. `fun_prop` proves
`ContDiff ℝ ⊤ energyCoordinate`; library lookup supplied
`hasFDerivAt_fst`, `hasFDerivAt_snd`, `HasFDerivAt.pow`, and
`LinearMap.range_eq_top` for the derivative/rank proof.

## Failed attempts and validation boundary

`first_check.log`, `second_check.log`, and `third_check.log` retain failed
derivative elaborations. Broad simplification did not reconcile the function
sum and natural-scalar multiplication with the target expression. The final
proof explicitly changes the function target and simplifies with `Pi.add_def`
and `nsmul_eq_mul`, alongside the power/cast reductions. Those failures do not
refute the mathematical formula and their automatically generated `sorryAx`
reports are not accepted proof artifacts.

`fourth_check.log`, `search_check.log`, and `final_check.log` record successive
successful checks. The final mathematical declarations report only
`propext`, `Classical.choice`, and `Quot.sound`; no source declaration uses
`sorry` or an extra axiom. This experiment closes one specific invalid
inference route, not the full normal-coordinate/coarea theorem.
