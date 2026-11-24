# Actual affine selected-cell countable limit exchange — 2026-09-26

Status: **proved for the actual affine selected allocation**. This does not
include the physical cemetery or establish a posterior ratio.

`N3AffineActualSelectedCellCountableExchange20260926.lean` proves that the
zero-normal Gaussian tangent charge of every actual selected cell is
summable. The zero-normal sections are disjoint because the physical cells
are disjoint under the same global affine coordinate, and their Gaussian
integrals sum to at most the full tangent Gaussian integral.

The principal direct caller
`tendsto_tsum_affine_actualSelectedCellNormalizedMass` proves

\[
\lim_{\epsilon\downarrow0}
\sum_{n\ge0}\epsilon^{-1}
  \int_{C_n} L_\epsilon(z)\,d\mu(z)
 =\sum_{n\ge0} q_n,
\]

where `C_n` is the literal promoted affine selected physical cell and `q_n`
is its exact zero-normal Gaussian tangent charge from
`N3AffineActualSelectedCellGaussianDCT20260926`.

The same file now proves
`tsum_affineSelectedCellLimitCharge_eq_one` and
`tendsto_tsum_affine_actualSelectedCellNormalizedMass_one`. The actual
selected cells cover every point of the literal affine zero fibre by
`zeroFibre_subset_nearLevelCanonicalAllocatedRegion`; pairwise disjointness
then makes their zero-normal tangent sections partition `ℝ`. Integrating the
standard tangent Gaussian PDF across this partition gives one, while the
normal Gaussian prefactor also equals one by its exact PDF integral. Thus
the displayed limit has the verified numerical value **1**.

The proof uses the already proved
`N2AffineActualSelectedFiniteHeadNoiseTail20260926.exists_initial_head_eventually_normalized_product_tail_lt`.
It does **not** assume the needed finite-noise uniform tail. A separate
bridge proves each real cell integral equals the `toReal` of the corresponding
common-frame product measure. Another general lemma proves that the real
countable sum minus any finite prefix equals the `toReal` measure of the
single physical later-cell union. That turns the existing product tail into
the precise common-head distance bound required by finite-head convergence.
The target-side tail follows from geometric summability; it is not assumed.

Focused verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/N3AffineActualSelectedCellCountableExchange20260926.lean
exit 0; all seven printed declarations use only propext, Classical.choice, Quot.sound
```

The cemetery is a separate full-evidence remainder, so this selected sum is
not yet a full-evidence asymptotic or posterior assertion.
