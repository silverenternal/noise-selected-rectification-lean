# G4 integrated dissipation kernel atom (2026-09-19)

`G4IntegratedDissipationKernel20260919.lean` proves a measure-level closure
step for the stationary dissipation argument.  For a continuous linear
operator `A`, state curve `u`, and measure `μ`, if
`‖A (u t)‖²` is Bochner integrable and has zero integral, then
`A ∘ u =ᵐ[μ] 0`.  The companion theorem derives the same conclusion from an
explicit integrated identity `energyDrop = 2 * ∫ ‖A(u t)‖²` and
`energyDrop = 0`.

The proof uses `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae` and the
square-zero norm calculation; kernel output has no `sorryAx` (only standard
propext/Classical.choice/Quot.sound axioms).  This is a conditional G4
atomic bridge: it does not supply the NSR-S energy identity, integrability,
operator-domain closure, or weak PDE/source identification.  Therefore G4-1
remains blocked.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/G4IntegratedDissipationKernel20260919.lean
```
