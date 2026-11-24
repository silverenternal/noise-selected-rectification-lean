# Profile-class fixed-root posterior rate: blueprint (2026-09-27)

For a periodic simple-root profile and a fixed label `i=(r,n)`, take the
literal physical box `profileClassRootBox profile ρ r n`. Its normalized
Gaussian-prior mass is exactly `ε²·isolatedScaledCellMass profile ρ ε i`
by `physicalRootBox_mass_eq_scaled`, with the same `ρ` as the actual box.
The already proved fixed-root dominated-convergence limit yields

```
mass_i(ε)/ε² → isolatedCellCoefficient profile i =: a_i > 0.
```

The **complete** physical evidence satisfies
`profileClassFullEvidence profile ε / ε → profileSheetFirstCoefficient profile
=: L_g > 0`, from the unconditional two-term theorem. For positive evidence,
the actual Bayes probability of this literal box is `mass_i(ε)/E_g(ε)`;
hence `Π_{g,ε}(C_i)/ε → a_i/L_g`.

To avoid an existential-radius mismatch, obtain `ρ,σ,δ,c` once from
`exists_common_root_box_radius`. Use that same `ρ` both for each fixed-root
DCT and for the countable root-union series/COV reassembly. The resulting
single Lean theorem states the root-union rate and **all** fixed-root rates
under one existential `ρ`; no independent radius choice or unproved bridge
is needed.

This is a theorem for the concrete periodic simple-root profile class and
literal Gaussian-prior physical boxes. It does not identify those boxes with
opaque canonical NSR-S selected cells or close a generic coarea theorem.
