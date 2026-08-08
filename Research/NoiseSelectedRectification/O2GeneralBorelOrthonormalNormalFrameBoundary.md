# O2-1 general finite-codimension Borel normal-frame bridge

## Exact formal result

`P1GeneralBorelOrthonormalNormalFrame.lean` generalizes the preceding
codimension-two construction to every *fixed* `m : ℕ`.  For a `C¹` map

```text
f : R^d → R^m,
```

it fixes the standard residual basis and defines raw normal coordinates

```text
q_j(x) = Df(x)* e_j,   j : Fin m.
```

At any point where `Df(x)` is surjective, Lean derives the strict quadratic
positivity of `Df(x) ∘ Df(x)*` from injectivity of `Df(x)*`.  It then defines
the frame by total deterministic `gramSchmidtNormed` on this fixed finite
family.

The nontrivial step is Borel regularity.  The development proves it by strong
induction over `Fin m`: at coordinate `i`, the recursive Gram--Schmidt term
is expanded into the finite sum of singleton projections over `j < i`; each
summand is Borel by the induction hypothesis, the Borel raw coordinate,
inner product, norm, total division, and scalar multiplication.  The final
inverse-norm normalization is Borel as well.  Thus no QR, Cholesky,
inverse-square-root, least-minor, or measurable-selector theorem is assumed.

The resulting total map `x ↦ frame(x)` is Borel over all of `R^d`.  At each
actual submersion point it is orthonormal and spans exactly
`(ker Df(x))ᶜ`; those statements use the independently proved linear
independence of the adjoint-coordinate family.

The current module also records the needed **variable-rank** refinement. At
every point, including one on a clean rank-deficient stratum, the subtype of
indices for which `frame(x,i) ≠ 0` is orthonormal and has span exactly
`(ker Df(x))ᶜ`. Thus the construction is a Borel ambient family plus a
rank-dependent partial orthonormal frame; it does not falsely treat the full
`m`-tuple as nondegenerate when `rank Df(x) < m`.

## Precise boundary

The statement is for every chosen finite target dimension, but it is not a
single theorem over arbitrary measurable normal bundles or a continuous
global trivialization. The nonzero subfamily handles the pointwise normal
space at a critical point, but the development has not yet split the finitely
many pivot patterns into measurable constant-rank chart domains or shown
continuity of a selected frame there. No global trivialization is asserted.

This completes the **frame-selection** prerequisite only.  It does not
overlap with nor discharge the normal-bundle/coarea task: nonlinear coarea
with a measurable Jacobian and Hausdorff fibres, countable compatible chart
covers, a normal injectivity/tube radius with Jacobian bounds, and posterior
fibre disintegration plus domination all remain separate obligations.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1GeneralBorelOrthonormalNormalFrame.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1GeneralBorelOrthonormalNormalFrame.lean
```

The printed dependency reports contain only `propext`, classical choice, and
quotient soundness; they contain no `sorryAx`.
