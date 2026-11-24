# Full periodic Gaussian-prior evidence: explicit-atlas second order

Write `E(ε)` for the actual Gaussian-prior likelihood integral over the
whole NSR-S Plane, `S(ε)` for the explicit sheet cell, `I(ε)` for the union
of all explicit isolated Plane boxes, and `R(ε)` for the explicit cemetery.
The explicit cells are measurable and disjoint and the cemetery is exactly
the complement. For positive noise the likelihood is integrable under the
standard Gaussian probability prior, so exact set-integral additivity gives
`E(ε)=S(ε)+I(ε)+R(ε)`.

The proved sheet theorem gives `(S(ε)-Lε)/ε²→0`, where
`L = C ∫ periodicSheetRescaledLimitDensity` and
`C = standardGaussianNormalizingConstant 2`. The proved isolated aggregate
gives `I(ε)/ε²→A`, where
`A = ∑' i, exp(-((periodicIsolatedIndex i : ℝ)^2+1)/2)/π`.
The explicit cemetery super-polynomial theorem at `q=2` gives
`R(ε)/ε²→0` under the same Gaussian prior. Add these three limits and use
the exact decomposition to conclude `(E(ε)-Lε)/ε²→A`, equivalently
`E(ε)=Lε+Aε²+o(ε²)` as `ε↓0`.

The exact evidence identity is independent of which measurable allocation
was used to prove it. The coefficient decomposition here is certified only
for the separate explicit periodic atlas; it is not a canonical selected
allocation statement.
