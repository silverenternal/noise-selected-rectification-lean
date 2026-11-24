# G2-2 affine selected-square live-density handoff

**Stage:** 02 physical-tail middleware. **Status:** `passed` locally; global frozen/live identification remains `blocked`.

## Exact Lean-facing atom

For a fixed affine-sheet centre `q`, let `affineSelectedSource q` be the
literal strict-IFT source. Given `rho` and

```lean
∀ w ∈ affineSelectedSource q,
  rho w = affineRawFrozenSeed affineGlobalProductWithLpEquiv w
```

produce a positive global-coordinate square whose ambient pullback lies in
that source and where the frozen-Haar pullback of `rho` equals literal raw
ambient density pointwise. Retain the seed frozen-product/raw-ambient mass
equality for the square.

## Proof atoms

1. Use the registered selected-square producer for positivity, actual source
   containment, and seed/raw mass equality.
2. Restrict the supplied selected-source equality to the pullback square.
3. Apply the registered cellwise raw/frozen seed bridge pointwise.

## Failure gate

No available affine theorem supplies the displayed equality for a live
inverse-COV density. The zero-envelope countermodel proves an upper envelope
cannot supply it. Without it, this cannot feed canonical COV, `sliceCharge`,
tail, coarea, posterior, PDE, or NSR-S claims.
