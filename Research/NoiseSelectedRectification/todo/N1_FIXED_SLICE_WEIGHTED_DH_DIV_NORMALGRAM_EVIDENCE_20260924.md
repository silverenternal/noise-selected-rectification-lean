# N1 fixed-slice weighted `dH / J` evidence (2026-09-24)

Artifact: `P2N1FixedSliceWeightedAreaCOV20260924.lean`.

`exists_owned_actualZeroSlice_dH_div_normalGram_integral` first derives one positive compact tangent-ball radius.  On every Borel subcell and for every measurable real function `w`, it proves

\[
\int_{\tau(C)}\operatorname{ofReal}(w(z)/J(z))\,d\mathcal H^n(z)
=\int_C J_\tau(t)\operatorname{ofReal}(w(\tau(t))/J(\tau(t)))\,d\mathcal H^n(t).
\]

Here `tau` is the actual Euclidean zero slice, `J_tau` is its actual metric Jacobian, and `J` is `data.normalGram`.  This is a specialization of the existing checked weighted area pushforward; it adds no area/coarea axiom.

Focused validation:

```sh
lake env lean Research/NoiseSelectedRectification/P2N1FixedSliceWeightedAreaCOV20260924.lean \
  -o /tmp/P2N1FixedSliceWeightedAreaCOV20260924.olean
```

The command exited 0.  The exported theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

Scope: local fixed-slice integral transport only.  It does not identify this image with a canonical allocation, construct a normal tube, prove a global coarea formula, or establish posterior convergence.
