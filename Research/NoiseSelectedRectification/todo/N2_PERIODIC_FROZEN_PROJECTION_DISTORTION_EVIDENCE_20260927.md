# N2 periodic F-side frozen-projection distortion (2026-09-27)

**State:** passed concrete local F-side normal atom; the complete same-cell
inverse-COV/zero-section `G_q` caller remains open.

For the actual periodic map `F(s,h)=(h sin(πs),h(h-1))`, the Lean module
`N2PeriodicFrozenProjectionDistortion20260927.lean` first computes
`DF(s,h)(0,1)=(sin(πs),2h-1)` and identifies its pairing with the active
sheet-centre residual vector `(sin(πs₀),-1)` as

`D(s₀;s,h)=1+sin(πs₀)sin(πs)-2h`.

On the explicitly checkable **same-centre** physical window
`|h|≤1/8`, `|sin(πs)-sin(πs₀)|≤1/4`, it proves

`D(s₀;s,h) ≥ (1+sin²(πs₀))/2 > 0`

and hence `D(s₀;s₀,0)/D(s₀;s,h)≤2`. A second theorem replaces the phase
condition by the coordinate condition `|s-s₀|≤1/(4π)` using the real sine
Lipschitz bound. The normal lower bound is uniform in the unbounded sheet
centre `s₀`; no centre-dependent derivative norm enters this atom.

The module also includes the actual Gaussian prior weight:

`prior(s,h)/D(s₀;s,h) ≤ 2 prior(s,0)/(1+sin²(πs₀))`.

Thus the centre/normal-determinant part of the physical coefficient is
quantitatively controlled on this window. Its moving tangent area factor
is separate.

The additional scalar theorem
`projected_tangent_over_liveGram_eq_frozen_over_vertical` proves the exact
two-dimensional cancellation between that moving tangent factor and the
live projected-residual Gram *when* they have the explicit projected-chart
forms. Their identification with the opaque original selected inverse
still requires a chart-germ theorem.

This calculation concerns the *actual* F-side derivative, but it is not yet
the `HasActualInverseSameCellDistortion` of
`N1GenericActualInverseGqDominationBoundary20260925`. That statement uses
the metric inverse Jacobian, including the moving tangent factor and live
canonical normal Gram, at every point of the **original canonical selected
image**. The current proof does not establish that every sheet-labelled
selected image lies inside the coordinate window. The source grid ball has
radius `1/(index+1)`, and existing Lean code does not give a uniform index
floor strong enough to imply `|h|≤1/8` and `|s-s₀|≤1/(4π)` for all selected
cells. Nor does it identify a globally bounded tangent-area ratio at the
same zero-normal retraction. The generic bridge still explicitly requires
strict Euclidean inverse germ agreement, the same-cell distortion estimate,
and a weighted countable area budget.

The normal-window condition is essential for this **factor-two** bound:
at the true tube endpoint `(s₀,s,h)=(0,0,1/2)`, the live pairing is zero
while its centre value is one. This does not assert that this endpoint lies
in a canonical selected cell.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/N2PeriodicFrozenProjectionDistortion20260927.lean
exit 0; all seven printed axiom sets are [propext, Classical.choice, Quot.sound]
```
