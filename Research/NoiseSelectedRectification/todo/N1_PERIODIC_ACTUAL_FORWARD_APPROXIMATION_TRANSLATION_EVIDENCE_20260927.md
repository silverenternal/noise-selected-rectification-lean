# N1 actual forward-map approximation transport, 2026-09-27

`N1PeriodicActualIFTProductTranslation20260927.lean` proves three checked facts for the *actual* periodic forward map:

1. A common two-period plane translation preserves displacement exactly.
2. The full first-order linearization error, using the actual Fréchet derivative at each translated base point, is exactly invariant under translation.
3. Therefore any `ApproximatesLinearOn` certificate for the actual forward map on a set `s` transfers with the same constant to the translated image of `s`.

Focused `lake env lean Research/NoiseSelectedRectification/N1PeriodicActualIFTProductTranslation20260927.lean` passed. All three `#print axioms` results contain only `propext`, `Classical.choice`, and `Quot.sound`.

This removes the **analytic forward-map** portion of a possible transport argument. It does **not** transport the entire selected strict-IFT product map or its `Classical.choose` source, and does not establish uniform balls for the original canonical chart along an infinite translation orbit. The chart also has a base-dependent tangent coordinate; that component and the source-choice relation remain separate obligations. The finite-window result in `N1PeriodicFiniteWindowActualCertificate20260927.lean` still has no all-integer extension.
