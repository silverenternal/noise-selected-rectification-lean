# Read-only review: actual rectangle tangent coefficient

Reviewed `P2ActualRectangleTangentCoefficient.lean` together with
`P2RectangleCoefficientFubini.lean`, the weighted DCT integrable endpoint,
and the actual normal/tangent cancellation endpoint. No source changes.

No correctness issue found in the requested checks:

- The cancellation radius is selected first. The weighted rectangle theorem
  receives it as a positive cap and returns `r ≤ cap`. Every cancellation
  use transfers tangent closed-ball membership through that exact inequality.
- The Fubini theorem consumes the complete signed product integrand's
  `Integrable` certificate returned by the weighted DCT, converted using
  `Measure.volume_eq_prod`. It does not infer signed Fubini from positivity
  or from integrability of the normal Gaussian alone.
- Multiplying the pointwise cancellation by the moving test `psi` is an
  exact commutative-ring rearrangement. The test has the same actual inverse
  slice argument before and after the cancellation.
- Moving the Haar factor and the Gaussian constant across their respective
  integrals uses the valid real `integral_const_mul` identity. The remaining
  pointwise algebra preserves the live denominator and prior density.
- The limit uses the identical scalar and radius and rewrites its endpoint
  through the proved coefficient equality.

Assembly boundary: the reviewed endpoint returns one existential radius,
not a theorem for every smaller radius. To combine with a separately derived
area radius, obtain the area cap first and pass it into a rectangle endpoint
that accepts an external cap. The new Bochner area coefficient endpoint is
valid for every radius at most its own positive cap, which supports that
order of quantifiers.
