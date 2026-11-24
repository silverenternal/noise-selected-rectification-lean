# One compact Euclidean physical slice supports signed area transport

`N1EuclideanJointCompactSliceWeightBridge20260927.lean` proves `exists_compact_actualSlice_integrable_signed_area`. For an owned clean-stratum point, Gaussian prior compatibility, and a continuous real observable, it chooses one positive radius in the actual `WithLp 2` tangent coordinate. Every Borel subcell of that closed ball has an integrable signed live physical Gaussian/normal-Gram weight on the actual inverse-slice image, an integrable tangent-Jacobian pullback, and the exact Euclidean Hausdorff area integral identity. It combines the previously proved actual injective slice-area theorem with the independent local integrability radius; it does not introduce an area axiom.

The theorem is local. It does not prove the global owner allocation, a shared finite-noise domination, or a posterior limit. Focused Lean compilation passed, and `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`.
