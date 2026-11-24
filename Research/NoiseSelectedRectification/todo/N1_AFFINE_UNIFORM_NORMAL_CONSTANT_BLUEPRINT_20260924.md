# N1 affine uniform normal constant blueprint (2026-09-24)

## Literal design

- normal coordinate: the first `real` coordinate of the existing explicit
  global affine product chart;
- common normal window: `Icc (-R) R`, independent of the allocation index;
- tangent owner at index `n`: `disjointifyCover base n`;
- coordinate cell: the existing
  `fibrewiseDisjointifiedCoordinateCell (Icc (-R) R) base n`;
- coupled density: the existing literal `affineCoupledDensity`;
- determinant envelope for the measure-preserving explicit global chart:
  the constant `1`;
- common normal/determinant constant: `ENNReal.ofReal (2 * R)`;
- same-cross-image charge: a supplied bound of the exact disjointified base
  volume by a coefficient times the Hausdorff mass of one named cross-image.

No old canonical physical region or canonical `sliceCharge` occurs in the
result.

## Proof atoms

1. The determinant envelope `1` is measurable and finite.
2. The product of that envelope with `affineNormalEnvelope` has integral at
   most `ENNReal.ofReal (2 * R)` on the one common window.
3. Tonelli/product domination bounds every tangent-base-only disjointified
   coordinate cell by the same constant times its own base volume.
4. Compose with an exact same-index base-area certificate to obtain one
   uniform same-cross-image bound for every index.
5. Export a COV handoff: any physical family whose exact mass equals the
   displayed coordinate integral inherits the same bound.

## Expected remaining producer

The theorem deliberately requires the exact base-area inequality for the
new disjointified tangent base.  This is the minimal geometric producer still
needed to instantiate the theorem with a concrete physical family.  It may
not be replaced by a whole canonical-child charge, since that would restore
the multiplicity problem.

