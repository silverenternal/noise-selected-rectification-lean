# Exact product-Haar normalization and inverse-chart Jacobian

For e:E≃L WithLp 2(A×T), prove the existing derived
linearProductHaarFactor(e.trans prodContinuousLinearEquiv) equals
normalGramFactor(e)^(-1). Test the existing exact Haar pushforward identity
with exp(-‖WithLp.toLp p‖²/2). The checked injective rectangular Gaussian
formula evaluates its pullback; WithLp's volume-preserving equivalence
evaluates the product integral. e equates the two dimensions, and the
strictly positive standard Gaussian mass cancels.

For any D:WithLp 2(A×T)→L E, use normDet multiplicativity and e's
injectivity to prove factor*abs(det(D∘e))=normalGramFactor D. Specialize e
to the actual euclideanRankSelectedProductDerivativeEquiv, and optionally
D to the actual inverse-chart derivative at a C1 point via the chain rule.
No factor, determinant equality, or normal/tangent Jacobian is supplied.
The final owned-ball endpoint obtains its radius and inverse-chart C1
regularity from exists_owned_euclideanLocalInverseC1Ball using the internally
derived canonicalTargetToAmbient; callers supply only actual clean data and
literal stratum ownership, not a coordinate equivalence or C1 certificate.
This only removes the ambientization/Haar factor; coarea and the remaining
normal/tangent Gram comparison are separate. Focused Lean and axiom checks
are required; no changes to integration configuration or ledger.
