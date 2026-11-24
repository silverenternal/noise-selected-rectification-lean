# G2-2 local intrinsic `G_q` density floor — evidence (2026-09-23)

## Registered Lean source

`G2_2LocalIntrinsicGqDensityFloor20260923.lean` is registered in both
`lakefile.lean` root lists and in `scripts/NSRTrustedBoundary.lean`.

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2LocalIntrinsicGqDensityFloor20260923.lean
```

passed. Its two `#print axioms` reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; the source has no `sorry` or `sorryAx`.
No global replay is claimed by this evidence.

## Exact result

At every point with `0 < normalGram z`, the literal closed-grid density is
bounded below by `gaussianWeight z / normalGram z`. At a declared stratum
anchor `x ∈ stratum alpha`, this principal term is positive and continuous
relative to `{z | normalRank z = normalRank x}`. Consequently the registered
theorem returns a positive ENNReal constant and a relative neighbourhood of
`x` on which the full literal density is at least that constant.

The full integrand is not asserted continuous: its closed-grid Taylor
selectors are only Borel. The proof instead uses its nonnegative terms and
its positive `1` term.

## Gate boundary

The returned neighbourhood is a fixed-normal-rank relative neighbourhood.
The theorem does not derive that an actual-slice Borel piece is contained in
it, nor canonical allocated-slice containment, dimension matching, or a
Hausdorff-area identity. It can feed the existing conditional
area-to-canonical-charge theorem after those separate hypotheses are proved.
It supplies no COV/product-measure transport, cylinder, envelope,
base-footprint charge bound, reassembly, or physical tail estimate. G2-2
therefore remains `in_progress`.
