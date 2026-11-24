# G2-2 affine explicit global physical consumer semantic audit (2026-09-24)

Status: **passed for the affine-only explicit consumer; canonical bridge remains blocked.**

## Literal object table

| Role | Explicit affine producer | Generic canonical consumer | Equality status |
|---|---|---|---|
| ambient space | `NSRSAmbient 2` | `NSRSAmbient 2` | literal same type |
| residual/skeleton | `affineSheetNSRSSkeleton` | caller's `data`; affine specialization uses the same skeleton | literal under affine specialization |
| coordinate | `affineSheetGlobalProductCoordinate` | `localCOVCellChart` built from `rankSelectedOrthogonalProductChart` | no equality proved |
| source/region | `affineSheetIdentityExplicitConsumer.source = univ` | union of least reciprocal-grid selected-source balls | no equality or containment proved |
| inverse measure | `volume` on `ℝ × ℝ` to ambient `volume` | local COV determinant route on selected balls | separate typed measure statement |
| zero slice | `affineSheetNSRSSkeleton.zeroFibre` | allocated canonical-stratum slice | no cellwise equality proved |
| charge | `intrinsicMeasure ... zeroFibre` at index zero | `sliceCharge ... n` on canonical allocated slices | no equality proved |
| physical complement | empty | complement of promoted canonical allocation | no equality proved |

## Valid compositions

`G2_2AffineExplicitGlobalPhysicalConsumer20260924.lean` packages the global
coordinate and its exact inverse with the same ambient volume statement
already proved in `G2_2AffineExplicitRawCoordinateBridge20260924`.  The
first coordinate is proved equal to `lineToScalar` of the literal skeleton
residual, so the normal-coordinate meaning is part of the typed producer.
The
one-cell allocation is Borel, pairwise disjoint, and covers that exact global
source.  Its one zero-slice charge uses the existing `intrinsicMeasure`
without changing the integrand, Hausdorff dimension function, skeleton, or
zero-fibre set.  Consequently the registered affine `G_q` budget proves the
literal charge series finite and the `NNReal` series summable.

Because the exact allocated region is `univ`, the complement set is literally
empty.  The residual-Gaussian integral and the bounded-test residual-Gaussian
integral over that same complement are therefore exactly zero for every
measure and every noise value.  `integral_eq_tsum_affineExplicitAllocatedCell`
also proves exact reassembly of an arbitrary ambient integral over this same
cell family; its residual-Gaussian specialization uses the true registered
likelihood and introduces no second allocation.

## Canonical boundary

No declaration has type `HasCanonicalNearLevelNonescape`; no declaration
constructs an `IsReciprocalGridCanonicalOwnedCOVCell`; and no declaration
mentions `nearLevelCanonicalAllocatedCell` or canonical `sliceCharge` in its
conclusion.  This is necessary: those names contain the opaque selected
strict-IFT source definitionally.  The explicit global consumer gives a
valid stronger affine specialization for global charge/tail bookkeeping,
but it is a separate interface rather than an inhabitant of the generic
canonical one.

It therefore does not close general G1-2/G2, nonlinear coarea, local frozen
density identification, posterior normalization, or any priority claim.
