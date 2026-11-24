# N1 common-radius external area certificate audit (2026-09-26)

## Verified local result

`P2ActualTangentSliceArea.exists_owned_actualZeroSlice_area_formula` already chooses a single positive radius
`min rD rA / 2`.  On every measurable `cell` inside its closed tangent ball it proves:

- the actual zero-slice lies in the owned stratum;
- `fderiv actualZeroSlice = actualTangentMap` on the closed ball;
- the Hausdorff image integral equals the `normalGramFactor` integral.

`P2NSRSAreaSqueezeNeighborhood.exists_posRadius_owned_areaSqueeze_neighborhood` independently supplies a positive compact closed-ball radius with injectivity, a remainder bound, and the upper secant bound yielding `LipschitzOnWith`.

## Remaining certificate boundary

A generic `ExternalInjectiveAreaCertificate` still cannot be manufactured from these atoms alone:

1. The squeeze theorem is stated on a closed ball and the actual-slice agreement theorem is stated on an open ball.  To obtain agreement on a closed ball, the final radius must be divided by two once more (closed-ball subset of the open ball).  This is routine bookkeeping but is not currently packaged in a caller.
2. The certificate's `external_area_formula` is intentionally an explicit input in `P2N1ExternalInjectiveAreaInterface20260926`; Mathlib/local atoms do not provide the external injective area theorem.  Existing local area identities cannot be silently relabelled as that external theorem.
3. Image measurability is derivable after (1) from compactness and continuity of the Lipschitz restriction, but requires the explicit transferred Lipschitz/equality proof.

Thus N1's strongest verified status is `common_radius_actual_zero_slice_area_formula = completed`, while `ExternalInjectiveAreaCertificate` remains `conditional/blocked` at the external area-formula boundary.  No theorem in this audit introduces an axiom or `sorry`.
