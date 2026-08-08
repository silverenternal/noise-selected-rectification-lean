# O2-1: Intrinsic scalar clean-fibre bridge — proved scope and boundary

## What is now derived

`P1PlanarScalarNormalFrame.lean` formalizes a non-chart example of the first
geometric layer needed by O2.  Let `f : R² → R` be `C¹` and let `x` be a
noncritical point, expressed intrinsically as
`0 < ‖(Df(x))^* 1‖`.  The module derives, rather than assumes:

- the Riesz normal `n(x) = (Df(x))^*1 / ‖(Df(x))^*1‖`;
- `‖n(x)‖ = 1` and `Df(x)n(x) = ‖(Df(x))^*1‖`;
- positivity and the exact value of the existing rectangular Gram factor on
  the normal line: `J(Df(x)|span(n(x))) = ‖(Df(x))^*1‖`;
- surjectivity of the *actual* derivative; and
- an `OpenPartialHomeomorph R² (R × ker(Df(x)))` from Mathlib's strict
  implicit-function theorem.  Its first coordinate is exactly `f`, it is
  defined at `x`, and it maps `x` to `(f x, 0)`.

For a global scalar submersion the normal is continuous, hence Borel
measurable.  The same construction is continuous on any specified
noncritical set.  This is a genuine nonlinear finite-dimensional derivation:
the example class includes arbitrary `C¹` scalar residuals, not only a
coordinate projection or a chart placed in a structure field.

## What this does **not** prove

This is deliberately not asserted to be O2's full nonlinear coarea bridge.
In particular it does not establish any of the following:

- a variable-codimension map `R^d → R^m` with `m > 1`, or a measurable
  orthonormal normal *frame* in that generality;
- compatibility, overlap control, or a countable measurable atlas of the
  local product charts;
- a normal injectivity radius or a tube parametrization;
- a nonlinear area/coarea identity with Hausdorff measures;
- a fibrewise disintegration, the `pi / J` posterior density, or the
  small-noise limit.

The local chart is therefore a prerequisite for, not a substitute for,
measure-theoretic coarea.  The source tree contains the exact **linear**
Hausdorff scaling theorem used by `P1RectangularNormalGram.lean`, and
Mathlib's strict implicit-function theorem used here.  A source-tree search
does not expose a general nonlinear coarea theorem ready to instantiate.

## Exact blocker for the next theorem

To close O2 honestly, introduce or formalize a finite-dimensional nonlinear
coarea theorem for a `C¹` (or locally Lipschitz) map `F : R^d → R^m`, with:

1. full rank `m` on the relevant clean locus (or an explicitly separated
   a.e. rank condition);
2. Borel/measurable and integrable test density, together with a measurable
   coarea Jacobian `J_m F`;
3. a countable local-product cover with controlled overlaps and a
   change-of-variables/area formula on each piece; and
4. for the posterior use case, integrable `pi / J_m F` on fibres plus the
   independent tail/tube domination assumptions needed to interchange the
   small-noise limit.

Nothing in the Lean module stores these conclusions as data, and no coarea
conclusion is encoded in a structure field.  Until these hypotheses are
formalized and discharged, O2 remains open beyond the proven scalar local
geometry above.

## Verification

Run from `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1PlanarScalarNormalFrame.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1PlanarScalarNormalFrame.lean
```

The Lean file prints its axiom dependencies.  The derived theorems use only
Mathlib's ordinary logical/classical foundations (`propext`, choice, quotient
soundness); they contain no `sorryAx`.
