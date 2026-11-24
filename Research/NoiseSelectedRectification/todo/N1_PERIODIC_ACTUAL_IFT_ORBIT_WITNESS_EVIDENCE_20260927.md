# N1 actual periodic strict-IFT orbit witness (2026-09-27)

## Checked theorem

`N1PeriodicActualIFTOrbitWitness20260927.lean` was checked with
`lake env lean Research/NoiseSelectedRectification/N1PeriodicActualIFTOrbitWitness20260927.lean`
from the repository root. The command exited 0. Each new theorem's
`#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`.

The file establishes that the physical two-shift maps Euclidean balls exactly
onto translated balls. It also identifies the forward and frozen orthogonal
coordinate formulas under the shift. Consequently, one actual forward-map
linearization witness yields translated approximation witnesses with one fixed
inner radius and one fixed approximation constant throughout the infinite
orbit. This is a theorem about explicitly transported witnesses.

The final theorem gives a precise conditional bridge to the literal canonical
strict-IFT source: if every translate of the original `Classical.choose`
neighborhood is contained in the independently chosen neighborhood at the
translated base, then those literal chosen sources share one positive inner
radius along the orbit.

## Boundary

The translated-neighborhood inclusion is **not proved**. Mathlib's
`Classical.choose` is applied independently at each base; the formula-level
periodicity of the forward map and its derivative does not identify these
selections. Therefore this file does not establish the original selected
strict-IFT infinite-orbit certificate, the complete canonical local COV
certificate, or canonical near-level nonescape. N1 remains `in_progress`.
