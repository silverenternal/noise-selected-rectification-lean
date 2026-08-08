# Global Radial Outside Numerator

`RadialTwistGlobalOutsideNumerator.lean` inserts the exact global radial gap
from `RadialTwistGlobalTerminalSeparation.lean` into the weighted separation
gate.  It proves three progressively stronger statements:

1. the complete unbounded outside Bochner numerator has an explicit
   separated-kernel/first-moment upper bound;
2. the variable gap profile, including `|(1-t)^-1|`, tends to zero because
   the gap converges to the positive terminal radius difference;
3. at the actual contracted centre of a strict interior core point, the full
   outside numerator tends to the zero vector.

This removes the outside-numerator item from the fixed-centre radial endpoint
obstruction.  What remains is the core-annulus contribution and promotion
from the contracted centre to the characteristic reached by the rectification
ODE.  No claim about global polar selection or pharmacological performance is
made here.
