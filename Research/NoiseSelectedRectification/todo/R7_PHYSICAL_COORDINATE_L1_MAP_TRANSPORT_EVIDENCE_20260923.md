# R7 physical-coordinate `L¹` map-transport evidence (2026-09-23)

## Scope

`R7PhysicalCoordinateL1MapTransport20260923.lean` formalizes the missing physical-to-coordinate step as a measure-level theorem. It is an interface, not a claim that the current R7 model satisfies its hypotheses.

## Kernel-checked results

Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/R7PhysicalCoordinateL1MapTransport20260923.lean
```

passed. The three exported theorems use only Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

- `physical_l1_eq_coordinate_l1_of_map` proves the physical `L¹` equality from a measurable map `Ξ`, the measure equality `Measure.map Ξ κ = μ`, physical-error measurability, and an a.e. coordinate error formula.
- `physical_coordinate_l1_eq_critical_tail_of_map` composes that equality with the scalar coordinate-tail integral identity.
- `tendsto_physicalDensityTV_zero_of_coordinate_map` composes the interface with the registered scalar-tail endpoint.

## Honest boundary

The map equality is precisely where a nonlinear Jacobian or Radon--Nikodym density must enter: it may be absorbed into `κ`, but must be proved for the concrete R7 model. Set-image agreement, coordinate bijectivity, and an unweighted pushforward do not establish it. The module also does not prove the input densities define probability laws, so its half-`L¹` conclusion cannot yet be described as total variation of R7 posterior laws.

## Next obligation

Instantiate `κ`, `Ξ`, `p`, `q`, and `coordinateError` from the actual R7 posterior/candidate construction, then prove the weighted restricted pushforward equality and a.e. density formula. A multibranch coordinate construction must use a branch-decomposed `κ`; one branch cannot represent an overlapping pushforward.
