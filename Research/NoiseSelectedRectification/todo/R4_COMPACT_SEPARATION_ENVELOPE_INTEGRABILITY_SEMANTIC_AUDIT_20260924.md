# R4 compact-separation envelope integrability semantic audit

Date: 2026-09-24

`R4CompactSeparationEnvelopeIntegrability20260924.lean` defines the three
literal functions `compactMiddleEnvelope`, `compactLeftEnvelope`, and
`compactRightEnvelope`, their sum `compactEnvelope`, and proves

```text
Integrable (compactEnvelope m n α) volume
```

under exactly `m > 0`, `n > 0`, and `α >= 0`.  The central piece is the
constant `3^α` on `Icc (-1) 3`; the left and right pieces are the displayed
indicators with their literal powers and exponential coefficients.

This is an integrability certificate for the defined `E` only.  There is no
pointwise domination theorem, no numerator estimate, no denominator floor,
no ratio or normalized-moment bound, and no conclusion for display (13) or
(14), normalized laws, TV, asymptotics, priority, or submission status.
