# N2 physical image null under embedding absolute continuity (2026-09-26)

## Kernel-checked artifact

`Research/NoiseSelectedRectification/N2PhysicalImageNullFromEmbeddingAC20260926.lean`

The module proves two map-side null transport statements. If `f` is a measurable
embedding and the candidate target measure satisfies `ν ≪ Measure.map f μ`,
then a measurable source cell of `μ`-measure zero has zero `ν`-measure on its
literal image. The restricted form gives the same conclusion inside a larger
image cell.

## Boundary

The absolute-continuity certificate is an explicit caller premise. The module
does not identify `ν` with a physical Hausdorff/coarea measure, nor construct
that certificate for NSR. It therefore supplies only the typed N2 interface.
