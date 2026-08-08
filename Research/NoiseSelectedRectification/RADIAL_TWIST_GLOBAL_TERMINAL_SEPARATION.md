# Global radial terminal separation

`RadialTwistGlobalTerminalSeparation.lean` strengthens the earlier
compact-plus-tail argument using structure specific to the actual radial
twist.

The file embeds `Real x Real` into `EuclideanSpace Real (Fin 2)` so that no
claim silently substitutes Mathlib's product max norm for Euclidean radius.
It then proves:

- `affineRadialTwist` preserves this Euclidean radius exactly;
- a strict core-interior point is separated at terminal time from **every**
  point in the complete core complement by
  `(sqrt Q - sqrt (Q-delta))^2` in squared distance;
- the contracted centre satisfies the radial amplitude bounds
  `(t-(1-t)s)|x| <= |G_(c,t)(x)| <= (t+(1-t)s)|x|`;
- the resulting global contracted radial gap is positive on a genuine
  neighborhood of `t=1`;
- the full outside posterior denominator is bounded directly by the separated
  Gaussian kernel, with no compact cutoff or kernel-height tail remainder.

Thus fixed-cutoff tightness is a valid fallback but is not the sharp terminal
argument for this radius-preserving family.  The remaining endpoint problem is
the vector numerator: its response contains `(1-t)^-1`, so one still needs a
weighted cancellation bound before identifying the quotient or rectification
velocity.  No `sorry`, custom axiom, or `opaque` declaration is used.
