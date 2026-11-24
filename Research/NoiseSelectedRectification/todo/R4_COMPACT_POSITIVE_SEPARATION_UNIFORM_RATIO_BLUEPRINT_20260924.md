# R4 compact positive-separation normalized-ratio blueprint

Date: 2026-09-24

Fix `m > 0`, `n > 0`, `alpha >= 0`, and `0 <= L <= 2`.  The target is the
literal compact-family estimate

```text
(∫ twoContactDistance L y ^ alpha * h m n L y dy) / H m n L
  <= (∫ compactEnvelope m n alpha y dy) / compactHFloor n.
```

First use `twoContactDistance L y <= |y|` and monotonicity of nonnegative-base
real powers to dominate the literal nearest-contact numerator by the already
registered `|y|^alpha*h` compact envelope.  Its integrability gives the
integral inequality.  Independently use the registered literal interval
`[0,1]` to obtain `0 < compactHFloor n <= H m n L`.

Divide the numerator comparison by positive `H`, then enlarge the resulting
nonnegative envelope quotient by replacing `H` with the smaller positive
floor.  The proof includes `L=0` and makes no scale transport.  It neither
reflects negative separation nor combines this compact estimate with the
large-positive estimate.
