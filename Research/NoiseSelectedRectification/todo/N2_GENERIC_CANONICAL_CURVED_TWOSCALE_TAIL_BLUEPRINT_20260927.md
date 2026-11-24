# Same-allocation generic curved two-scale Gaussian tail blueprint

Target: a conditional Gaussian tail for the literal `nearLevelCanonicalAllocatedCell` tail, with no change of allocation and no `G_q` inference.

1. F-side retraction: on each literal selected cell, `projection z` remains in that index's canonical source and the zero fibre, with `dist z (projection z) ≤ κ ‖residual z‖`. The existing generic retraction theorem places `projection z` in that cell's own/earlier-owner zero trace.
2. Chart alignment: the chart sends each literal selected cell into `disjointifyCover U n`, and sends each owner zero trace into `Z n`. A positive Lipschitz ceiling bounds `dist (chart z) (chart (projection z))` by `L * dist z (projection z)`. This explicitly checks that common-frame charge uses the same selected allocation.
3. Geometric cover: `U n` are open, `Z n` lie on `{a0} × T`, and the zero line is covered by `U`. Compact tangent cores then have a finite source head, yielding a shrinking normal strip over the tangent tail for later cells.
4. Analytic charge: the chart pushforward of the actual prior is dominated by `M` times `normal.prod tangent`; the normal measure has a rank-`q` ball bound; tangent measure is tight. These are independent Jacobian, normal small-ball, and tangent tightness obligations.

For a low-residual point in cell `n`, its projected owner lies in that cell's zero trace. Chart alignment and the Lipschitz bound put its chart image in the `n`-th common-frame incidence cell at radius `B*t`, where `B = L*κ + 1 > 0`; the `+1` makes the thickening inequality strict even for closed sublevels. Hence the entire literal selected-tail sublevel is contained in the chart preimage of one countable incidence union. Apply the curved-chart one-time charge at a target coefficient scaled by `B^q`; choose the noise scale beneath the resulting head-dependent cutoff. The generic two-scale Gaussian consumer then yields an arbitrarily small normalized actual selected likelihood tail.

Boundary: this is conditional on all displayed geometric and analytic hypotheses. It is neither unconditional NSR-S nor a consequence of `G_q` alone.
