# R4 fixed-Gaussian high-order contact evidence

`P2HighOrderContactScaling.lean` now checks the following chain without
`sorryAx`:

* `integrable_monomialProfile` and `monomialConstant_pos` establish that
  `C_k = integral exp(-u^(2*k)/2)` is finite and strictly positive for
  `k > 0`.
* `integral_monomialLikelihood` gives the exact whole-space Lebesgue scaling
  `epsilon^(1/k) * C_k` at positive noise.
* `tendsto_weighted_monomial_mass` gives the weighted version for a bounded
  continuous fixed weight.
* `tendsto_gaussianPriorMonomialMass` specializes the weight to the fixed
  normalized `N(0,1)` density shifted by `a`; its limiting coefficient is
  positive by `gaussianPriorMonomialCoefficient_pos`.

The proof uses a fixed Gaussian prior, full Lebesgue integration, and the
right-hand noise filter at zero.  It makes no claim about a multi-zero
polynomial, posterior normalization, ambient tightness, or the clean NSR-S
theorem.  In particular, different contact orders can be compared only after
a separate global localization theorem has been formalized.
