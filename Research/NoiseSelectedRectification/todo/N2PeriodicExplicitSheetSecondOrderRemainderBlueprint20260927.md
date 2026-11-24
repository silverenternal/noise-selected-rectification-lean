# Sheet second-order remainder: proof blueprint

Let `S(ε)` be the genuine explicit Plane sheet-cell likelihood and let
`L = C ∫ periodicSheetRescaledLimitDensity`, where
`C = standardGaussianNormalizingConstant 2`. The established COV is
`S(ε)=C ε ∫ periodicSheetRescaledDensity ε` for `ε>0`. Hence the desired
statement is the derivative-at-zero limit
`(∫ density ε - ∫ limitDensity)/ε → 0`.

The raw rescaled kernel has the exact factorization

`raw(ε,s,u) = limit(s,u) * exp(ε*u³ - ε²*(u²+u⁴)/2)`.

Its derivative at zero is `limit(s,u)*u³`, odd in `u`; the full-space
integral is zero. The moving window `|εu|≤1/2` is symmetric in `u`.

For DCT of the difference quotient, split it into a raw-kernel quotient
inside the window and a missing-limit tail outside. The inequality
`|exp x-1| ≤ |x|(exp x+1)` bounds the raw difference by the perturbation
times `raw+limit`. Both kernels are bounded by the existing Gaussian
majorant on the window; for `0<ε≤1`, the resulting quotient is bounded by
`(2|u|³+u²+|u|⁴)*majorant(s,u)`. Outside the window,
`1/ε ≤ 2|u|`, so the missing-limit quotient is bounded by
`2|u|*majorant(s,u)`. Polynomial times the two-coordinate Gaussian is
integrable. This single envelope supports DCT of the complete moving-window
quotient, whose pointwise limit is `limit*u³`.

The odd integral vanishes by Fubini and reflection in the normal coordinate.
The resulting actual Plane sheet remainder is `o(ε²)`, proved in
`N2PeriodicExplicitSheetSecondOrderAtoms20260927.lean`. Combining it with
the isolated aggregate and the super-polynomial cemetery is a separate
full-evidence reassembly step. Keep the explicit-atlas label throughout;
it is not the canonical selected allocation.
