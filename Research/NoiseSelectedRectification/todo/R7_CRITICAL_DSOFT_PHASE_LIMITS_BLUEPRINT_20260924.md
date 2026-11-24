# R7 critical soft-cutoff outer limits — 00→01 blueprint

**Stage 00 literal object lock.**  The outer map is exactly

```text
criticalEscapeDsoft phase = (1 + exp phase)^(-1/2),
```

as defined in `R7CriticalEscapeHGAlgebra20260924`.  The input is an arbitrary
real-valued phase on one filter; this atom introduces no root sequence,
escape coordinate, reference measure, or replacement cutoff.

**Stage 01 atomic obligations.**

1. From `phase → -∞`, derive `exp phase → 0` and hence
   `criticalEscapeDsoft phase → 1`.
2. From `phase → +∞`, derive `1 + exp phase → +∞` and use the negative-power
   limit to obtain `criticalEscapeDsoft phase → 0`.
3. Keep the statements filter-polymorphic so the later literal
   `g(A r)-g(A)` producer can compose with them directly.

This atom proves only the response of the outer map to phase divergence.  It
does not prove that the critical phase diverges for any physical sequence.
