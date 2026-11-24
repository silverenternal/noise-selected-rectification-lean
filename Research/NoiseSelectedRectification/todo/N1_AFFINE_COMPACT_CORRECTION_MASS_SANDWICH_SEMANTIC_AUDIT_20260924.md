# Semantic audit: compact correction mass sandwich

- The hull uses the same global affine coordinate, centre and `P.squareRadius`.
- The whole literal open `P.cell` is contained; no half-radius refinement is
  substituted.
- The correction is the exact live/explicit ratio already registered.
- Lower and upper bounds are first proved for its positive real realization,
  then transported pointwise through `ENNReal.ofReal`.
- Both mass inequalities use the same ambient volume, cell, translated-raw
  density and aligned physical density.
- A live selected mass conclusion still requires the exact same-cell COV
  equality; it is not inferred from compactness.

Status: **root serialized focused Lean replay passed; pending registration and full replay**.
