# Explicit periodic isolated cells: second-order coefficient blueprint

This concerns the separate explicit Plane atlas, not a canonical selected allocation. The first-order sheet coefficient remains a separate theorem. Fix an isolated index `i`, and write `n = periodicIsolatedIndex i`.

1. The actual Plane Gaussian-prior likelihood mass is exactly `C` times the P1 integral over `periodicIsolatedTube n`, by `periodicExplicitGaussianCellMass_eq_P1Cell`, where `C = standardGaussianNormalizingConstant 2`.
2. Translate the open tube using `periodicIsolatedTubeCoordinate n (u,v) = (n+u,1+v)`; its Jacobian is one. Rescale both coordinates `u=εa`, `v=εb`; the Jacobian is `ε²`. The exact preimage window is `|εa|<1/4` and `|εb|<1/2`.
3. The resulting density is the window indicator times
   `exp(-((n+εa)^2+(1+εb)^2)/2) * exp(-((1+εb)^2 * ((sin(πεa)/ε)^2+b²))/2)`.
   The `sin(πεa)/ε` quotient can be written `πa * sinc(πεa)`, making the raw kernel continuous at `ε=0`.
4. At fixed `(a,b)`, the window eventually contains the point. The limit density is
   `exp(-(n²+1)/2) * exp(-(π²a²+b²)/2)`.
5. Within the window, the existing isolated energy lower bound yields `a²+b²/4` after division by `ε²`. The prior is bounded by the existing branch budget. Thus an integrable dominating function is
   `exp(1/32) * periodicIsolatedGaussianBudget i * exp(-a²/2) * exp(-b²/8)`.
6. DCT gives convergence of the rescaled full-plane integral. COV and the first-order file's transport identity then give the **same Plane cell's** `ε⁻²` limit.
7. Fubini and the Gaussian integral give `∫ exp(-(π²a²+b²)/2) da db = 2`, since `π>0`. The unnormalized P1 coefficient is therefore `2 exp(-(n²+1)/2)`. Multiplication by `C=1/(2π)` gives `exp(-(n²+1)/2)/π` for the actual normalized Gaussian-prior mass. Keep the integral form as the theorem target until this normalization is proved in Lean.

No `O(ε²)` estimate alone identifies this coefficient. The first-order result must not be relabeled as second-order, and no canonical-selector claim follows from this explicit atlas.
