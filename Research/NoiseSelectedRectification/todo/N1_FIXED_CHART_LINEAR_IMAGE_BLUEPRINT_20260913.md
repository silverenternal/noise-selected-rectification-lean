# N1: fixed-chart linear-image comparison

## Target and reason

For one fixed C¹ immersion `f : E → F`, every point x has injective derivative
L = Df(x). Existing NSR-S bounds only normalize the chart at its original
base, so applying them to separately recentered charts would not compare a
single pair of measures. The present route keeps f and its domain fixed.

## Proof nodes

1. Injective finite-dimensional L has an inverse Lipschitz constant K > 0.
   Strict differentiability with tolerance δ/K gives a positive closed ball
   B around x on which `‖f(u)-f(v)-L(u-v)‖ ≤ δ ‖L(u-v)‖`.
2. The triangle inequality yields relative secants `(1-δ)‖L(u-v)‖ ≤
   ‖f(u)-f(v)‖ ≤ (1+δ)‖L(u-v)‖` on every subcell C of B.
3. The selected inverse of L on L(C) allows a Lipschitz map from L(C) to
   f(C). Conversely use the selected inverse of f. Hausdorff image bounds
   compare the two literal image sets. No extension outside these images is
   used and no nonlinear area identity is assumed.
4. The existing **linear** rectangular area theorem gives exactly
   `H^k(L(C)) = ofReal(L.normDet) H^k(C)`. Thus the local bounds retain the
   frozen Jacobian at x rather than replacing it by 1.

## Remaining assembly, not claimed by these nodes

The actual fixed-chart instantiation is now also proved: intersect the
existing owned C¹ ball with the positive normDet window (tolerance 1/2).
At every point of that one ball, C¹ gives strict differentiability and
positive normDet implies derivative injectivity by the rectangular normDet
criterion. Apply nodes 1–4 with the unchanged slice function. This closes the
every-point normalization obligation without differentiating a newly chosen
chart or assuming an isometric derivative away from the original base.

Continuity of this positive normDet field still needs to be combined with
the new comparison to compare the frozen Jacobian with the
actual Jacobian on the same ball. For each δ choose a countable subcover of
the fixed domain, disjointify, and sum the comparisons for the two fixed
measures (image Hausdorff and Jacobian-weighted domain Hausdorff). Finally
let δ decrease to zero. Measurability of images, the countable-cover and
measure gluing theorem, and this final ENNReal limit remain explicit
obligations; shrinking one ball at the original base proves no global equality.

No gate promotion follows from a local linear-image comparison alone.

## Checked implementation

`P2FixedChartLinearImageComparison.lean` proves all four nodes and the actual
NSR-S specialization `exists_owned_fixedChart_everyPoint_frozenJacobian_bounds`.
The principal quantifiers are

`∃ r > 0, ∀ u ∈ ball base r, ∀ δ ∈ (0,1), ∃ ρ > 0, ∀ C ⊆ closedBall u ρ`.

The chart is `inverseTangentSlice data hclean x` throughout: x is fixed while
u varies. The scalar is its true `inverseTangentSliceMetricJacobian ... u`.
Cells need no measurability assumption for these outer Hausdorff bounds.
For later measure assembly, impose the necessary Borel/image measurability
and restrict cells to the owned fixed domain.
