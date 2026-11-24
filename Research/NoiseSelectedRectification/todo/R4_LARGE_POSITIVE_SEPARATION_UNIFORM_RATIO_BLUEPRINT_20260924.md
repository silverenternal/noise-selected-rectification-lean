# R4 large-positive-separation uniform ratio — blueprint

Date: 2026-09-24

For natural `m,n` with `m>0,n>0`, real `α>=0`, and real `L>=2`, define the fixed profile constants `A = ∫ leftWeightedTransformedProfile m n α` and `B = ∫ rightWeightedTransformedProfile m n α`, and root constants `c = 2 exp(-(3/2)^(2n)/2)` and `d = 2 exp(-(3/2)^(2m)/2)`. Prove the literal normalized weighted moment is at most `A/c+B/d`.

The prior fixed-`L` envelope supplies numerator scale factors `L^(-(1+α)n/m)` and `L^(-(1+α)m/n)`. The two-root floor supplies separate denominator terms `c L^(-n/m)` and `d L^(-m/n)`. Since `L>=2`, prove the weighted scales are at most their respective root radii from `-(1+α)q<=-q`; divide each nonnegative numerator term by its own positive denominator term, then add.

This target is deliberately only the large positive regime. It must not claim compact separation, negative reflection, all separations, display (13), or display (14).
