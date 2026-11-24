# N2 actual affine product density and selected-cell trace (2026-09-26)

## Blueprint

The predecessor is the registered standard Gaussian prior for the literal
affine skeleton, plus the exact global coordinate `(a,t) = (normal, physical
tangent)` and the already proved actual-posterior product factorization.
The obligation here is stronger at the *unnormalized likelihood* level:
transport the same Gaussian prior multiplied by the full residual
likelihood, retaining its real physical tangent coordinate, then restrict
it to one actual promoted selected physical cell.

## Lean result

`N2AffineGlobalPhysicalProductDensity20260926.lean` proves that the map of
`affineSheetStandardGaussianPrior.withDensity (ofReal ∘
residualGaussianLikelihood ε)` by `affineSheetGlobalProductCoordinate` is
exactly

```text
((gaussianReal 0 1).withDensity
  (fun a => ofReal (exp (-(a^2)/(2 ε^2))))).prod (gaussianReal 0 1).
```

The `t` coordinate is the absolute physical tangent position; there is no
selected-cell chart translation in this global law. The file also rewrites
this measure exactly as a density over one common Lebesgue product frame:
`(gaussianPDF 0 1 a * ofReal(exp(-a²/(2 ε²)))) * gaussianPDF 0 1 t`.
For each actual
`nearLevelCanonicalAllocatedCell n`, the file defines its trace as the
preimage under `affineSheetGlobalProductCoordinateInv` and proves its exact
likelihood `lintegral` against the registered prior equals the product
measure of that trace. It then converts this to the **real Bochner set
integral** of the shared density over the same Lebesgue frame. No rectangle,
artificial cell, or separately normalized law is substituted.

The trace is proved equal to the previously defined
`affineSelectedGlobalCell`; its family is pairwise disjoint. By instantiating
`N2CommonFrameDisjointProductBudget20260926` with the common density, the
file proves the actual all-selected-cell likelihood sum is bounded by

```text
ε * (∫ a : ℝ, exp(-‖a‖²/2)) * gaussianPDFReal 0 1 0.
```

The bound holds for every positive `ε` and uses no cell-dependent constants.

Focused verification from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineGlobalPhysicalProductDensity20260926.lean
```

The command exits `0`; the printed axioms for the product law, explicit
normal density, physical-cell trace, real likelihood integral, and countable
total budget are only
`propext`, `Classical.choice`, and `Quot.sound`.

## Boundary

The actual trace need not be a product set or normal cylinder. The total
`O(ε)` budget is **not** a uniform finite-head tail statement: it gives no
single finite head whose omitted mass is `o(ε)` uniformly as `ε ↓ 0`.
The theorem also does not prove a fixed-cell limit or global posterior
limit. The next atom is a quantitative comparison of the normal sections of
the *actual traces* with their zero sections, uniform enough for the selected
allocation. Replacing a trace by a tangent rectangle without a geometric
proof fails this gate.
