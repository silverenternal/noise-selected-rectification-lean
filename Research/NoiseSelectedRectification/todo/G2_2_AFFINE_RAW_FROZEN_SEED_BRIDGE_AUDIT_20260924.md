# G2-2 affine raw/frozen-Haar seed bridge audit

The new module proves an exact pointwise equality only for the explicitly
constructed `affineRawFrozenSeed e`.  It is a density calibrated from
`affineExplicitRawDensity` by the reciprocal Haar factor of a supplied linear
equivalence `e`.

For a live density `rho`, the equality on a cell needs the explicit hypothesis

```lean
∀ w ∈ cell, rho w = affineRawFrozenSeed e w.
```

No current affine selected strict-IFT source theorem supplies that hypothesis,
nor an equality between the selected frozen coordinate and the global raw
coordinate.  The raw envelope countermodel remains applicable: envelope data
does not determine the live density.  Therefore this module is neither a
live canonical COV instantiation nor a `sliceCharge`, tail, coarea, or
posterior theorem.
