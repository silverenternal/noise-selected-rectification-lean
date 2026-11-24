# A summable weighted target for the original isolated root budget

`N2PeriodicIsolatedWeightedGqSummabilityCriterion20260927.lean` proves that the integer quarter-Gaussian `exp(-k²/4)` is summable by the existing Mathlib theta-series atom. It combines this with the **live** root-envelope theorem to establish

`∑' k, ofReal (exp(k²/4)) * periodicIsolatedIntrinsicGqValue q k ≠ ∞`

for every exponent `q`. More generally, if a nonnegative coefficient `a k` satisfies `a k ≤ C * ofReal (exp(k²/4))` for one finite `C`, the actual root series `∑' k, a k * periodicIsolatedIntrinsicGqValue q k` is finite.

The caller-facing theorem `rootLikelihood_tsum_ne_top_of_quarterWeighted_sameOwnerGq` takes an arbitrary rootwise likelihood mass `mass k` satisfying `mass k ≤ a k * periodicIsolatedIntrinsicGqValue q k`, and concludes `∑' k, mass k ≠ ∞` under that coefficient envelope. Thus the exact missing local input is explicit in its `hcell` premise.

This is a quantitative **sufficient interface** for a later same-owner full-cell likelihood-to-`G_q` comparison. It does not itself prove that the current selected-cell coefficient, which contains `exp(‖root_k‖²/2)` and a reverse-area constant, satisfies the interface. The companion obstruction file proves that direct summation of even the base factor loses all `q=0` Gaussian decay. The true isolated-label likelihood remains separately summable by the established source argument.

Focused `lake env lean` compilation passed. The four printed theorem dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`.
