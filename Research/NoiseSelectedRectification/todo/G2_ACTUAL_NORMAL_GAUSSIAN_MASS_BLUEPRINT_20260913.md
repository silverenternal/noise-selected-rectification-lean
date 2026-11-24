# Actual raw normal Gaussian integral

Use `exists_owned_zeroSlice_actualNormalMap_gram` to derive a positive-radius owned zero-slice ball and the actual derivative normal-map normDet identity. Shrink to a closed tangent ball of half that radius. Exact WithLp normal-zero distance makes every point of this closed tangent ball belong to the owned open coordinate ball.

Both the F normal Gram and frozen residual normal Gram are positive because each canonical normal restriction is injective. Their ratio makes the actual normal map normDet nonzero, hence the actual normal map is injective. Apply the independently proved rectangular Gaussian mass and integrability theorems, rewrite the normDet ratio, and simplify the reciprocal to `(2*pi)^(normalRank x/2) * J_B / data.normalGram(z)`.

Expose the literal raw fderiv applied to `(u,0)`, the true source dimension `normalRank x`, actual zero-slice stratum membership, the exact integral, and genuine integrability. No determinant formula, positivity, injectivity, or radius is supplied as an endpoint assumption. This is the full normal slice coefficient; tangent integration, Jacobian/Gram cancellation, and intrinsic Hausdorff identification remain separate nodes.
