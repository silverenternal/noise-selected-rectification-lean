# Capped actual physical intrinsic limit

The local physical-to-Hausdorff theorem previously chose one common radius
for area, cancellation, DCT, and COV, but its exported positive endpoint had
no caller-supplied upper radius. This atom exposes the composition operation
needed by later local constructions: given any positive `cap`, select one
radius `r` with `0 < r` and `r <= cap` that still carries all of those same
ingredients.

The proof takes the minimum of the existing area cap, cancellation cap, and
external cap before invoking the already checked capped full-rectangle DCT.
It then repeats the established normal-first Fubini, pointwise cancellation,
Hausdorff identification, positivity, and COV/linear-product transport on
that returned radius. The conclusion is deliberately local. It makes no
countable allocation, intrinsic-budget, or global posterior claim.
