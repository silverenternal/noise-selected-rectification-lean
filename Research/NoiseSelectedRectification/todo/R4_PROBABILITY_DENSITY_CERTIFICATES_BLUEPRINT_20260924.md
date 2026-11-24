# R4 probability-density certificates — 00→01 blueprint

## 00. Exact gap

The registered display-(14) route bounds the normalized raw and
selected-contact expressions in Lebesgue `L¹`, but an `L¹` expression alone
does not certify that either normalized function is a probability density.
The manuscript additionally assumes the prior is pointwise nonnegative.

## 01. Atomic target

For the literal kernels

`f(y) = ρ(δ*y) * h m n L y`

and

`g(y) = nearestContactWeight ρ δ L y * h m n L y`,

add `hρnonneg : ∀ x, 0 ≤ ρ x` and prove:

1. both normalizers are strictly positive;
2. `f / ∫f` and `g / ∫g` are pointwise nonnegative;
3. both normalized functions are integrable and have Lebesgue integral one.

The raw normalizer consumes the existing relative-`L¹` estimate and strict
margin `θ < 1`. The selected normalizer consumes the existing Hölder
half-floor. No new kernel, selector, measure, or asymptotic regime is allowed.

The output is a `LebesgueProbabilityDensityCertificate`; no conventional
supremum-over-events TV claim is part of this atom.
