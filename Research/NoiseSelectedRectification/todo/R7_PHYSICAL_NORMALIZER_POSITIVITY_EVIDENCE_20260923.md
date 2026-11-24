# R7 physical normalizer positivity evidence (2026-09-23)

**Status:** passed, kernel checked.

`scalarPhysicalIteratedNormalizer_pos` in
`R7ScalarPhysicalPosteriorObjects20260923.lean` proves for every real `L,beta`
that the manuscript physical iterated normalizer is strictly positive.

The proof first uses the checked Fubini identity to rewrite the normalizer as
the product-Lebesgue integral of the literal raw density. It proves that raw
density continuous even for arbitrary real `beta`: the positive factor
`(1+x^2)^beta` is rewritten as `exp(log(1+x^2)*beta)`. Since the raw density
is nonnegative, integrable, and nonzero at `(0,0)`, the product volume's
open-positive-measure property yields strict positivity of the integral.

This is stronger than a pointwise positivity observation. It supplies the
nonzero denominator required to define a normalized physical density. It does
not itself construct that density, establish unit mass, or prove a coordinate
map identity.

Focused source compilation and registered target build passed. The theorem's
axiom report contains only `propext`, `Classical.choice`, and `Quot.sound`.
