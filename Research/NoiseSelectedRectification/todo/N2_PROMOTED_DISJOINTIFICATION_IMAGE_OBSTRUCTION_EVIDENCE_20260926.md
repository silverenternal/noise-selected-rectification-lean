# N2 promoted disjointification/image obstruction (2026-09-26)

## Verified Lean evidence

`N2DisjointificationImageObstruction20260926.lean` compiles with no
`sorryAx`.  The theorem
`exists_noninjective_image_disjointifyCover_neq` constructs
`X = Fin 2`, `Y = Unit`, the constant map `f`, and source cells
`U 0 = {0}`, `U 1 = {1}` (all other cells empty).  At index `1`, Lean proves

```text
f '' disjointifyCover U 1 ≠
disjointifyCover (fun k => f '' U k) 1.
```

The source cells are disjoint, but their constant images coincide.  Hence
source disjointification and image-side disjointification do not commute in
general.  The companion theorem
`image_disjointifyCover_eq_of_injective` is only the existing conditional
consumer: under an explicit `Function.Injective f`, it delegates to
`image_disjointifyCover_eq`.

## Consequence for promoted NSR cells

`N2NearLevelCanonicalSubcellCOVAssembly20260926.lean` proves measurable chart
images and ambient square-COV determinant identities for each actual promoted
source subcell.  `N2NearLevelCanonicalStratumSlicePhysicalBase20260926.lean`
proves that the labelled zero-fibre slice is its own physical base and retains
the same ambient chart-image integral.  Neither file proves that the physical
chart is injective on the union of allocated source cells, nor that a
zero-fibre/Hausdorff image operation commutes with the source disjointification.
The finite countermodel demonstrates that this missing image certificate is a
logical requirement, not a cosmetic strengthening.

Therefore no generic promoted-cell Hausdorff image identification is claimed.
The affine calibration may use its separately proved chart/image formula, but
it cannot be promoted to the generic allocation theorem by the two square-COV
files alone.

## Axiom check

Both declarations in the Lean file report only the project’s accepted logical
boundary (`propext`, `Classical.choice`, `Quot.sound`) and no `sorryAx`.
