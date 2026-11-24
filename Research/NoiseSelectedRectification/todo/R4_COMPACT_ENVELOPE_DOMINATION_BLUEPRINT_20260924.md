# R4 compact envelope domination blueprint

Date: 2026-09-24

For `0 <= L <= 2`, combine the already certified three pointwise bounds for
`|y|^alpha * h m n L y` with the three indicator pieces of
`compactEnvelope m n alpha`.

The cases are exhaustive: `y < -1`; `y ∈ Icc (-1) 3`; and otherwise.  In the
last case, failure of the first two cases implies `3 < y`.  Each case reduces
the envelope indicators to the corresponding sole nonzero piece.  The right
tail uses `neg_div` to identify its displayed exponent with the envelope's
literal exponent.

Then apply `Integrable.mono'` to the registered integrability of the envelope.
The measurable literal kernel is continuous, and its nonnegativity follows
from nonnegativity of both the real power and `h`.

No quotient, normalizer, ratio, display, normalized law, TV, asymptotic, or
separation-reflection conclusion is in scope.
