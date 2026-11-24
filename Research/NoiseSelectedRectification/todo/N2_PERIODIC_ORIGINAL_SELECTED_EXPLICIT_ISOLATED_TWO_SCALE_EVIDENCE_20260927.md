# Original selected allocation: explicit isolated image and two-scale budget

`N2PeriodicOriginalSelectedExplicitIsolatedTwoScaleBridge20260927.lean` composes the already proved original selected-label partition with the new explicit nonlinear COV chart on the **same original isolated-labelled physical subunion**. It proves the exact identity

\[
\int_{I_{\rm selected}}L_\varepsilon\,d\gamma
 = c_2\int_{H(I_{\rm selected})}
       \rho_\varepsilon(H^{-1}w)\,|\det DH^{-1}(w)|\,dw,
\]

where `H(s,y)=(s,y(y-1))`, `c₂=standardGaussianNormalizingConstant 2`, and the image is of the original disjointified selected isolated set. This image term is at most `selectedIsolatedLikelihoodConstant * ε²`. The full original selected likelihood is exactly the sheet-labelled physical likelihood plus this image term, hence is at most the sheet-labelled physical likelihood plus `C_iso ε²`. For `0<ε≤1/2`, the same isolated subunion has full-posterior probability at most `selectedIsolatedPosteriorRateConstant * ε`.

The file also rewrites the all-sheet-labelled projected-`G_q` mixed budget so its second term is the **explicit isolated image likelihood**. It is bounded by `K_q` times the full Gaussian evidence plus `C_iso ε²`; no new isolated intrinsic `G_q` claim is made. This is a direct physical/image connection that was absent from the earlier mixed source-charge theorem.

Scope: all statements use the original canonical selected allocation and retain its explicit `hnonescape` premise. The likelihood and rare-event conclusions need no additional `J` comparison. They do not remove `hnonescape`, supply an exact rare-event coefficient for the selected isolated labels, or close the generic N2 intrinsic Hausdorff owner budget. Off-sheet points owned by sheet labels remain inside the sheet-labelled term; the all-sheet projected charge covers their *weighted projected* quantity but is not asserted equal to their physical likelihood.

Focused `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedExplicitIsolatedTwoScaleBridge20260927.lean` passed. All five printed axiom sets contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`.
