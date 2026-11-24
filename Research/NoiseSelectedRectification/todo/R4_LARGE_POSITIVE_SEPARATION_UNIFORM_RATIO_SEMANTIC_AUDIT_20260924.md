# R4 large-positive-separation uniform ratio — semantic audit

Date: 2026-09-24

`R4LargePositiveSeparationUniformRatio20260924.lean` exports `normalized_weightedMoment_le_largePositiveUniformConstant`.

| Item | Audited meaning |
| --- | --- |
| Numerator | Literal Lebesgue integral of `twoContactDistance L y ^ α * h m n L y`. |
| Denominator | Literal `H m n L`, bounded through the registered two-root floor. |
| Constants | `A,B` are fixed-profile full-line integrals and `c,d` are positive exponential root-floor coefficients; none depends on `L`. |
| Division | The left numerator term is divided by `c*leftRootRadius`; the right term by `d*rightRootRadius`; every factor is proved positive/nonnegative as needed. |
| `rpow` order | From `α>=0`, positive `m,n`, and `L>=2`, the proof establishes `-(1+α)q<=-q` for `q=n/m,m/n` and applies monotonicity of `L^x`. |

The hypotheses are exactly `m>0`, `n>0`, `L>=2`, and `α>=0`. There is no compact `0<=L<=2` argument, negative-`L` reflection argument, or combined separation cover. The result does not evaluate `A` or `B`, assert display (13)/(14), normalize a probability law, establish TV or asymptotics, or affect priority/submission status.
