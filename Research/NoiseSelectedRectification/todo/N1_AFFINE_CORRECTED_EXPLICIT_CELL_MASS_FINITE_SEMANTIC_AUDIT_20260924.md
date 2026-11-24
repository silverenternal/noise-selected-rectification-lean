# Semantic audit: corrected explicit aligned-cell mass finiteness

- Cell: exactly `P.cell` throughout.
- Reference measure: exactly ambient `volume`, restricted once to `P.cell`.
- Real integrand: exactly the physical Gaussian-likelihood integrand in the
  aligned inverse-COV premise.
- ENNReal density: exactly `affineAlignedPhysicalWeight P prior epsilon`.
- Corrected measure: exactly
  `affineCorrectedExplicitCellMeasure P prior epsilon`.
- Transfer: uses the registered pointwise correction/equality theorem, with
  the same `P`, `prior` and `epsilon`.
- No positivity or probability conclusion is claimed.

Status: **root serialized focused Lean replay passed; pending registration and full replay**.
