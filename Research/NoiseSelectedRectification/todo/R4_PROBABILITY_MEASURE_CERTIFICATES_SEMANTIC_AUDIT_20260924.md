# R4 probability-measure certificates — 03 semantic audit

The Lean artifact consumes the preceding density certificates directly.  Its
objects agree definitionally with the registered signed-variation bridge:

- reference measure: real Lebesgue `volume`;
- positive-density conversion: `ENNReal.ofReal`;
- positive measure constructor: `r4DensityMeasure`, whose body is the exact
  `volume.withDensity` expression above;
- raw density: `ρ (δ*y) * h m n L y` divided by its own literal integral;
- selected density: `nearestContactWeight ρ δ L y * h m n L y` divided by its
  own literal integral;
- indices and parameters: the same `m,n,ρ,A,α,δ,L,τ,M` used by the density
  certificates.

The global premise `hρnonneg : ∀ x, 0 ≤ ρ x` is passed to both source
certificates.  The generic bridge uses pointwise nonnegativity to identify
the real integral with the `lintegral` of `ENNReal.ofReal`; it uses the exact
integral-one field to prove `measure univ = 1`.

Thus the output is Mathlib's literal `IsProbabilityMeasure` property for the
same two `withDensity` measures used by the signed-difference theorem.  The
artifact does not define or prove a supremum-over-events distance, so the
conventional setwise-TV endpoint remains open at that independent bridge.
