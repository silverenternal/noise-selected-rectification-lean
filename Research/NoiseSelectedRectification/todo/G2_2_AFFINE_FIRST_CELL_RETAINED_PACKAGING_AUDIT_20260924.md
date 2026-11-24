# G2-2 affine first-cell retained packaging semantic audit (2026-09-24)

## Identity audit

`G2_2AffineFirstCellRetainedPackaging20260924.lean` replays the literal
parameterized producer.  Its objects are unchanged:

| Object | Retained identity |
|---|---|
| centres | the enumeration selected by the Lindelöf cover |
| parent sets | `refinedSourceWindowNeighborhood` of the selected centre |
| ambient cells | `disjointifyCover U` |
| tangent cells | the cells returned by `exists_owned_ambient_ball_restricted_local_section_graph_area` |
| slice map | `actualZeroSlice` at that same selected centre |
| floor domains | the actual affine `V(center i)` produced by the intrinsic-density floor theorem |
| reassembly measure | `euclideanHausdorffMeasure n` on both sides |

The proof does not substitute a canonical child, a selected-head candidate,
or a different slice map.

## Derived label-zero facts

For the actual constructor,

```text
B 0 = disjointifyCover U 0 = U 0.
```

The first equality is definitional packaging.  The second is proved from the
definition of `disjointifyCover`: there are no preceding indices at zero.
The producer already proves that `U 0` is open and contains `center 0`.
Therefore `IsOpen (B 0)` and `center 0 ∈ B 0` are conclusions of the real
constructor, not fields postulated for an arbitrary allocation.

## Same-centre radius audit

After building the concrete `A`, the proof applies both local theorems at
the literal point `A.allocation.anchored.center 0`:

1. `exists_owned_common_euclidean_topological_zeroSlice_window` gives a
   positive full-coordinate closed ball in the target of the exact selected
   chart, with `actualZeroSlice = chart.symm` on frozen coordinates;
2. `exists_affineAnchoredCertifiedAreaWindow` gives a positive tangent ball
   with the exact all-measurable-subcell `volume = H¹(image)` identity.

The package takes the minimum of these two positive radii.  Monotonicity of
closed balls transports both conclusions to this one radius.  Thus the
centre, selected chart, actual slice, tangent measure, Hausdorff measure, and
radius are literal-identical across the stored middleware.

## Scope boundary

The result does not prove that the original whole `tangentCell 0` lies in the
new inverse ball.  The older local-section interface hides the radius that
would establish that relation.  A later selected square may instead be
shrunk into the stored ball.  The result also makes no open/centred assertion
for labels `i > 0`, since disjointification may remove their centres.

Consequently this is a scoped producer closure.  It does not prove
same-canonical-child incidence, a slice-charge bound for an allocated child,
the general G2 theorem, novelty, or priority.

