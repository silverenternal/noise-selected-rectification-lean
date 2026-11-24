# Actual affine Euclidean-disk incidence and one-time Gaussian charge

The canonical affine parent source at index `n` is the Euclidean ambient
ball centered at the already-selected stratum point `b_n`, with its exact
reciprocal-grid radius `r_n`. In the common global physical coordinate
`p=(a,t)`, it is an open Euclidean disk with center `(0,c_n)`, where
`c_n=(planeToPair b_n).1`. This is established as an exact source identity,
with no replacement cover or selected-index re-enumeration.

For any `p` in that disk, projection to `(0,p.2)` remains in the same disk:
its squared Euclidean distance from the center drops by `a²`. The
least-index selected-cell rule then assigns the projected zero endpoint to
the same cell or an earlier cell. A residual sublevel point `|a|≤t` lies
within product distance `|a|<2t` of that zero endpoint. Thus the actual
selected tail sublevel set lies in one physical incidence tube.

For one-time mass, use the existing true affine compact-core finite-head
source tube. Its selected head covers a normal neighborhood of every compact
tangent core. Later actual selected cells avoid this tube by disjointness.
The incidence union, whose zero labels lie on the zero line, is therefore
contained in one normal strip over the tangent complement. The standard
Gaussian normal density ceiling and tangent tightness charge this union by
`o_head(1) * t`, with no sum over selected indices.

The intended last theorem combines the exact localization and charge with
the restricted Gaussian evidence estimate under the existing explicit
`hnonescape` and zero-fibre nonemptiness premises. It must use the actual
`affineSelectedGlobalCell` family and its original canonical source indices.
All Lean statements will be followed by focused compilation and
`#print axioms`. The existing `N2AffineActualSelectedFiniteHeadNoiseTail20260926`
provides an independent cross-check, not a premise substituting for incidence.

Blueprint written before Lean. Completed in
`N2AffineDiskIncidenceLocalization20260927.lean`,
`N2AffineDiskOneTimeIncidenceCharge20260927.lean`, and
`N2AffineDiskGaussianSelectedTail20260927.lean`. Focused `lake env lean`
checks pass for each file. Every printed theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx`. The last theorem states
the eventual normalized Gaussian tail directly over the global-coordinate
images of the original `nearLevelCanonicalAllocatedCell` family, under the
existing explicit `hnonescape` and zero-fibre nonemptiness premises. These
premises are not discharged here.
