# Semantic audit: selected-subset integrability inheritance

- Physical domain changes only from `P.cell` to its literal subset `B_S`.
- Coordinate domain changes only from `e ⁻¹' (chart '' P.cell)` to
  `e ⁻¹' (chart '' B_S)`.
- The physical Gaussian-likelihood integrand is textually unchanged.
- `Xi`, `e`, the live Jacobian determinant, prior factor, residual likelihood
  and ambient volume are textually unchanged.
- No equality between raw explicit and live selected densities is introduced.
- No measurability conclusion is inferred from integrability.
- The appended measurability theorem is derived separately from the exact
  identity `childCoord = parentCoord ∩ T ⁻¹' S`; it does not infer
  measurability from `IntegrableOn`.
- Concurrently added physical and coordinate integrability theorems were
  retained verbatim.  Only their bundle calls were fully qualified.

Status: **merged focused Lean replay passed for five printed endpoints, with
only `propext`, `Classical.choice`, and `Quot.sound`; pending registration and
full replay**.
