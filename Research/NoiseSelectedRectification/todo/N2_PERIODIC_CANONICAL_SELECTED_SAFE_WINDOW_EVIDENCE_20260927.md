# N2 original periodic selected-cell F-side safe window (2026-09-27)

**State:** passed conditional *same-original-cell* projected-normal caller;
full canonical inverse-COV-to-`G_q` majorant remains open.

`N2PeriodicCanonicalSelectedSafeWindow20260927.lean` reads the actual least
reciprocal-grid index of a canonical selected cell and its literal source
radius `r_n=1/(k_n+1)`. For a sheet-centred cell with base `(s₀,0)`, it
proves that `r_n≤1/8` and `r_n≤1/(4π)` put **every point of that original
cell** in the F-side safe window. It then applies the previously proved
actual-map coefficient bound there:

`prior(s,h)/D(s₀;s,h) ≤ 2 prior(s,0)/(1+sin²(πs₀))`.

No new allocation is used: membership comes from
`nearLevelCanonicalAllocatedCell_subset_canonicalSourceOfIndex` and the
actual reciprocal-grid source ball. A separate theorem shows `k_n≥15`
is sufficient for both radius inequalities, using `π<4`.

**Why this is conditional:** the least valid index is chosen by `Nat.find`.
The existing `isCanonicalOwnedCOVCell_mono` can certify *smaller replacement
balls*, but does not shrink the original selected ball. Conversely, a
uniform valid grid certificate gives `k_n≤N`, so it bounds original radii
from below, not above. No current theorem proves `k_n≥15` or the equivalent
safe-window inclusion for every periodic sheet-labelled selected cell.
Splitting an original cell into safe and unsafe subregions preserves the
allocation only if the unsafe remainder is kept and estimated; the current
factor-two normal argument gives no bound there.

The complete `HasActualInverseSameCellDistortion` also includes the moving
tangent factor and live canonical normal Gram of the *opaque selected
inverse*, plus strict Euclidean chart germ agreement. The separate scalar
identity `projected_tangent_over_liveGram_eq_frozen_over_vertical` proves
the cancellation that would occur for the explicit two-dimensional
projected-residual coordinates, but those explicit factors have not yet
been identified with the original selected inverse. Thus this module is
not a generic `G_q` majorant or epsilon-dependent transport proof.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicCanonicalSelectedSafeWindow20260927.lean
exit 0; four printed axiom sets: [propext, Classical.choice, Quot.sound]
```
