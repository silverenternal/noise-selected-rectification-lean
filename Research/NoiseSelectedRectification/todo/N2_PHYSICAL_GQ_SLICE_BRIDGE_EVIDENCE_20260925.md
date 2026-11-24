# N2 labelled physical zero-slice `G_q` bridge (2026-09-25)

`P2NSRSPhysicalGqSliceBridge20260925.lean` proves a genuine physical
slice-to-intrinsic budget inequality. Under a common Hausdorff dimension
certificate `stratumDim alpha = k`, the intrinsic closed-grid `G_q` integrand
restricted to each labelled `nearLevelCanonicalAllocatedStratumSlice` is
bounded by the corresponding literal `closedGridIntrinsicGqStratumMass`.

The proof uses only the literal slice inclusion in the labelled owner stratum
and monotonicity of restricted Hausdorff measures. It does not require a
chart-image representation of the full disjointified near-level cell.

Scope boundary: this is a zero-fibre labelled-slice estimate. It does not
supply the normal/off-fibre physical likelihood domination, label injectivity,
common physical `Spec`, or global posterior assembly.
