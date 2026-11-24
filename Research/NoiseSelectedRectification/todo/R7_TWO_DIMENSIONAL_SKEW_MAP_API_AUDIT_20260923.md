# R7 two-dimensional skew-map API audit — 2026-09-23

Status: **product API available; parameter-dependent skew transport remains
the next proof task.**

The local Mathlib sources provide `Measure.map_prod_map`, product
`withDensity` rewrites, and `lintegral_prod`.  These suffice when the two
coordinate maps are independent maps of their respective factors.

The R7 coordinate map is not of that form: its normal component is
`u = a_beta(x) * y / exp(-L)`, so it depends on the first coordinate.  The
existing product-map theorem therefore cannot establish the required map
equality by instantiation.  The registered fixed-fibre integral theorem does
provide its exact fibre identity, including the transformed kernel.

Mathlib does contain `MeasurePreserving.skew_product`, but it requires every
fibre map to push one fixed source measure to one fixed target measure.  The
R7 rescaling pushes Lebesgue measure to an `x`-dependent multiple of Lebesgue
measure, so this theorem also does not apply until the reciprocal Jacobian is
absorbed into a jointly defined target density.

`Measure.bind` and `Measure.bind_apply` are available and can express the
`x`-dependent conditional target family.  No ready-made `map_bind` transport
theorem is available in the installed API.  The finite-window proof must
therefore establish equality on Borel sets through `bind_apply` and the
sectionwise fibre indicator identity.

The next admissible atom is a finite-window skew-product `Measure.map`
theorem whose hypotheses explicitly include measurability of `a_beta`, a
finite weighted source, and the fibre indicator identity for every Borel
target section.  Its output must retain both sign tags and the square
Jacobian.  No product-API shortcut or posterior conclusion is licensed by
this audit.

The presently registered R7 fibre result is a real Bochner-integral identity.
It is insufficient for the `map_skew_eq_bind` premise, which requires an
`ENNReal` measure equality for every Borel fibre section.  The next concrete
input is therefore a finite-window fibre indicator COV theorem; without it,
instantiating the bind interface would be circular.
