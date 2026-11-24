# Isolated-family second-order aggregate blueprint

This concerns the separate explicit periodic Plane atlas. The fixed isolated
cell coefficient is already proved as
`exp(-((periodicIsolatedIndex i : ℝ)^2+1)/2)/π` for the normalized Gaussian
prior. The sheet has a distinct first-order coefficient.

1. For every positive `ε`, transport each Plane cell to its P1 isolated tube.
   Its scaled mass is nonnegative and bounded by a constant multiple of
   `exp(1/32) * periodicIsolatedGaussianBudget i`, using the existing
   `periodicPosteriorDensity_isolatedTube_mass_le` and the exact cell
   transport. This majorant is summable over `i`.
2. Apply `tendsto_tsum_of_dominated_convergence` to the already proved
   fixed-cell second-order limits. This identifies the total isolated mass
   divided by `ε²` with the sum of the exact coefficients.
3. Use the disjoint, measurable Plane cells and integrability of the bounded
   likelihood under the standard Gaussian probability prior to identify the
   sum with the integral over the literal union of all explicit isolated
   Plane boxes. Thus the aggregate theorem is for the actual likelihood,
   rather than a symbolic sum only.
4. The coefficient series may remain named `∑' i, exp(-((index i)^2+1)/2)/π`.
   Because `periodicIsolatedIndex` enumerates all integers bijectively, it
   can also be reindexed as `(exp(-1/2)/π) * ∑' n : ℤ, exp(-n²/2)`; an explicit
   theta-function name is optional, not needed for convergence.
5. A full-evidence second-order expansion would require the sheet remainder
   `(sheetMass ε - ε * sheetFirstOrderCoefficient)/ε²` and the cemetery
   remainder. The cemetery is super-polynomially small, but the existing
   sheet DCT only gives `o(ε)`; it does not by itself provide an `ε²`
   coefficient. The sheet's rescaled raw kernel has first derivative at zero
   proportional to `u³` times an even Gaussian in `u`; its integral should
   cancel by oddness. Thus a zero sheet `ε²` coefficient is analytically
   plausible, but it still needs a justified differentiation or uniform
   remainder bound through the moving window. Do not add the isolated
   coefficient to the full evidence until that sheet remainder is proved.
