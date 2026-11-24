# Independent audit: R7 log-power asymmetric coefficients (2026-09-14)

Status: **passed for the stated exact family.** This audit checks the
standalone proof and does not make a priority or publication claim.

## Algebra and phase split

The fibre substitution `z=F_(eta,c)/epsilon` gives the exact signed
normalizer integral stated in the evidence record.  Its `c` factor occurs as
`sqrt(c^2+exp(S_L))`, so a fixed `c=d` is exactly `d^(-1)` times the base
integral at `L+log d`; the sign and square factors are both retained.

For `eta<=1`, the shifted cutoff differs from `T_L` by `O(1)`.  The original
transition discrepancy is `o(1)`, while `H_eta(T_L)` diverges.  Deleting a
fixed head costs `O(1)` under the global lower bound.  The two one-sided tail
squeezes therefore give the claimed branch constants `1/(2c_s)` and their
sum.

For `eta>1`, `w_eta/c` is integrable by the lower coefficient bound, and the
direct transformed density is a probability base density times a multiplier
in `(0,1]` that tends pointwise to one.  Bounded convergence and Scheffe are
applicable.

## Joint-law check

For `eta<=1`, the signed cumulative density has leading factor
`H_eta(T_L)/(2 K_L^c c(s sqrt(t_L(r))))`.  Below the cutoff its exponential
tends to one; above it tends to zero away from `z=0`.  The resulting a.e.
limit has sign weight `c_s^(-1)/(c_+^(-1)+c_-^(-1))` and integrates to one.
Scheffe therefore proves the claimed TV convergence.

## Adversarial boundary

Taking constant but unequal tails, for example `c(x)=2` for large positive
`x` and `c(x)=1` for large negative `x`, forces limiting positive-sign mass
`1/3`, not `1/2`.  This falsifies any fair-sign version of the strengthened
claim.  If a coefficient approaches zero on a fixed head, the reciprocal
integral can become nonintegrable; the head estimate used in the proof then
fails.  Hence neither the tail asymmetry nor the positive global lower bound
may be removed by this argument.
