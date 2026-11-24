# Coordinate-invariant rectangular normal Gaussian mass

For finite-dimensional real inner-product spaces U,V and an injective
continuous linear map A:U→V, prove the genuine whole-space integral
∫ exp(-‖A u‖²/2) du = (2π)^(dim(U)/2) / normalGramFactor A.

First prove the square-map formula from Mathlib's exact Haar pushforward
scaling by the inverse absolute determinant and GaussianFourier's integral.
For a rectangular map, its actual range has dimension dim U. Choose an
orthonormal isometry from that range to U and compose it with A.rangeRestrict.
The resulting square map preserves ‖A u‖ and its normDet equals A.normDet by
codomain restriction and isometry composition. The temporary coordinate
choice disappears from the final formula.

Instantiate A with DF restricted to ker(DF)-orthogonal. Its injectivity and
Gram equality with data.normalGram are existing derived facts, not supplied
hypotheses. Its domain dimension is data.normalRank. Derive the project
linearNormalLikelihood full-normal integral and integrability.

This does not identify the actual rectangle's entire joint/tangent Jacobian
or prove the global coarea assembly. No arbitrary coordinate determinant or
Gaussian conclusion is supplied as a hypothesis. Blueprint precedes source;
focused Lean check and transitive #print axioms gate the result.
