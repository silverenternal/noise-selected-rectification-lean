# N2 promoted-cell chart-overlap COV (2026-09-26)

`N2PromotedCellChartOverlapCOV20260926.lean` proves the exact same-cell identity
for the actual F-derived promoted allocation cell `A_n`, its selected nonlinear
chart `Φ_n`, and every real integrand `g` integrable on `A_n`:

```text
∫_{A_n} g(w) dw
  = ∫_{A_n ∩ Φ_n⁻¹(A_n)} |det DΦ_n(z)| g(Φ_n(z)) dz
    + ∫_{A_n ∖ Φ_n(A_n)} g(w) dw.
```

The first term is obtained from the existing canonical Borel-subcell square
COV theorem applied to the measurable preimage-refined source subcell. The
second is exactly the portion of the literal posterior cell absent from its
selected chart image. It is a physical ambient remainder, not a zero-slice or
Hausdorff remainder. The proof needs no cell=image assumption and no
conditional likelihood comparison. Focused `lake env lean` replay passes with
only `propext`, `Classical.choice`, and `Quot.sound`.

This identifies the earliest remaining typed geometry: prove the remainder
`A_n ∖ Φ_n(A_n)` is negligible/suppressible for the actual finite-noise prior,
or cover it by other normal charts while preserving the original allocation.
Even after that, an epsilon-uniform Jacobian/likelihood majorant and physical
Hausdorff/coarea identification remain separate obligations. The theorem does
not imply the `hraw` premise of the literal posterior cell-mass bridge.
