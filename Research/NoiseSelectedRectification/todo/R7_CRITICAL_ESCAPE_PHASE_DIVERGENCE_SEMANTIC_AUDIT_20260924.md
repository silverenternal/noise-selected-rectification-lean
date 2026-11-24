# R7 critical escape phase divergence — stage 02 semantic audit

**Artifact:** `R7CriticalEscapePhaseDivergence20260924.lean`  
**Disposition:** passed away from the unit interface.

The two phase theorems concern exactly
`criticalEscapeG (A i * r) - criticalEscapeG (A i)` for one common scale
`A i`.  Below the interface the theorem has hypotheses `0 < r` and `r < 1`
and concludes `atBot`; above it has `1 < r` and concludes `atTop`.  The two
soft-cutoff corollaries feed those literal phases into
`criticalEscapeDsoft`, producing limits `1` and `0`, respectively.

The proof is deterministic in an arbitrary filter with `NeBot`.  It assumes
only `A → atTop`; it neither invokes nor weakens the scalar root equation.
There is no measure or physical pushforward in this module.  The statements
exclude `r=0,1`, do not supply an almost-everywhere argument, and do not prove
convergence of the complete `criticalSourceQL` product.
