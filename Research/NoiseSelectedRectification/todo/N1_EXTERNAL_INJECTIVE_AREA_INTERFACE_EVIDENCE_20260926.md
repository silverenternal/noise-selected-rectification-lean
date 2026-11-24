# N1 external injective area-formula interface (2026-09-26)

## Status

`conditional` / external theorem boundary.  This node is compiled Lean
middleware, not a proof of the classical injective area formula.

## Kernel artifact

`P2N1ExternalInjectiveAreaInterface20260926.lean` defines
`weighted_image_eq_integral_of_external_injective_area` and the certificate
structure `ExternalInjectiveAreaCertificate`.

For a finite-dimensional Euclidean map `f : E → F` and measurable domain
`S`, the caller must provide all of:

* `IsCompact S`;
* a Lipschitz certificate (`∃ K : NNReal, LipschitzOnWith K f S`);
* `Set.InjOn f S`;
* the pointwise coefficient identity
  `‖D f u‖ₙ = c u` on `S`;
* the external injective area equality
  `μ_H^dim E (f '' S) = ∫_S ‖D f u‖ₙ dμ_H^dim E`.

The theorem rewrites the last integral to `∫_S c` by measurable-set
congruence.  No `axiom`, `sorry`, or opaque analytic declaration is added;
the external formula is an explicit argument (`harea`) and remains visible
in the dependency graph.

## NSR instantiation boundary

For `f = actualZeroSlice data hclean x`, the intended coefficient is
`normalGramFactor (actualTangentMap data hclean x (p₀.fst,u))`.  Existing
`P2ActualTangentSliceArea` supplies the derivative identity on a certified
owned ball, but a final NSR caller still has to provide the classical area
formula (or a proved equivalent) on each compact Borel cell.  The interface
does not infer compactness, Lipschitzness, injectivity, Hausdorff image
measurability, or normal transport from square COV data.

## Verification

Focused command:

```text
lake env lean Research/NoiseSelectedRectification/P2N1ExternalInjectiveAreaInterface20260926.lean
```

passes.  `#print axioms` reports only the ordinary Mathlib foundations
`propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx` and no
user axiom.  The node must remain `conditional` until the external theorem is
cited and its hypotheses are supplied for the physical fixed slice.
