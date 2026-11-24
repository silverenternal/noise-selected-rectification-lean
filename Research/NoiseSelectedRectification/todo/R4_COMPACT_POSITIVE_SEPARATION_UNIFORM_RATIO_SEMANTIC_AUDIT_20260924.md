# R4 compact positive-separation normalized-ratio semantic audit

Date: 2026-09-24

`R4CompactPositiveSeparationUniformRatio20260924.lean` proves exactly, for
natural `m,n` with `m>0`, `n>0`, real `alpha>=0`, and `0<=L<=2`,

```text
(∫ twoContactDistance L y ^ alpha * h m n L y dy) / H m n L
  <= (∫ compactEnvelope m n alpha y dy) / compactHFloor n.
```

The numerator is the literal nearest-contact weighted kernel: it is not
silently replaced in the theorem statement by `|y|^alpha*h`.  The latter is
only an explicitly proved pointwise majorant.  `compactEnvelope` is independent
of `L`, so the displayed right-hand side is uniform over the stated compact
parameter interval.  `compactHFloor n` is strictly positive and is proved no
larger than the literal `H m n L`; both divisions therefore use the stated
order direction.

This is a compact-positive middleware result, including the zero-separation
endpoint.  It does not prove a single constant combined with `L>=2`, a
negative-`L` reflection transport, an all-separation theorem, manuscript
display (13) or (14), a normalized probability law, TV/Scheffe control,
asymptotics, priority, or publication readiness.
