# G2-2 affine aligned coupled-envelope middleware blueprint (2026-09-24)

Status: `passed` as a conditional typed middleware atom; it does not close the
live-density comparison or normal-integral producer.

## Human statement

Fix an `AffineAlignedFirstNormalTubeCell P`.  Put

```text
b(P) = min (P.R.c 0) 1.
```

The retained floor coefficient is positive, hence `b(P)` is positive and
finite.  On the literal selected normal and tangent subtype spaces at the
anchored centre, use

```text
N_P(a) = b(P)⁻¹ * affineNormalEnvelope(lineToScalar(a)),
B_P(t) = b(P).
```

If the actual frozen-Haar pulled density is pointwise dominated, on the exact
normal-window/product-footprint used by the aligned consumer, by the existing
coupled density evaluated at the coerced normal and horizontal tangent
scalars, then it is dominated there by `N_P(a) * B_P(t)`.  Moreover `N_P` and
`B_P` are measurable and `B_P <= P.R.c 0` on the exact aligned base
footprint.

## Predecessors and literal objects

- `G2_2AffineAlignedFirstNormalTubeCell20260924`: supplies the same `P`,
  centre, `P.cell`, coefficient `P.R.c 0`, and consumer domain.
- `G2_2AffineCoupledNormalEnvelope20260923`: supplies the square-completion
  inequality for the literal `affineCoupledDensity`.
- Normal scalar: `lineToScalar ((a : SourceNormal ...) : Line)`.
- Tangent scalar: `(planeToPair ((t : SourceTangent ...) : Plane)).1`.

No global product coordinate, raw seed, or physical density is identified
with the live selected inverse-COV density.

## Atomic proof skeleton

1. Prove `0 < b(P)` from `P.R.c_pos 0` and `0 < 1`.
2. Prove `b(P) != top` from `b(P) <= 1`.
3. Apply the existing coupled Gaussian square-completion inequality after
   coercing the dependent subtypes to their literal ambient spaces.
4. Cancel `b(P)⁻¹ * b(P)` using positivity and finiteness.
5. Prove measurability by composition with the continuous ambient coordinate
   maps; the tangent weight is constant.
6. Prove the base bound from `min_le_left`.

## Failure / retirement gate

The node must retain an explicit live-density domination premise unless a
separate theorem proves it for
`frozenHaarPulledProductDensity (euclideanRankSelectedProductDerivativeEquiv
...) rho`.  A raw/global seed equality is not admissible evidence for that
premise.  If subtype coercions do not yield the exact scalar arguments above,
record the mismatch instead of rewriting by analogy.

## Implemented boundary

The focused theorem constructs the advertised envelope and proves all four
structural consumer fields.  Its remaining `hlive` premise compares the exact
selected frozen-Haar density with the coupled density on the exact product
domain.

The implementation also chooses the explicit zero-centred normal ball
`ball 0 P.squareRadius`, bounds the scaled envelope integral by its constant
upper bound times the volume of that ball, and proves the resulting ENNReal
constant is not top.

An independently developed normal-window atom uses a centred intrinsic norm
envelope.  That function is not definitionally the scaled scalar envelope in
this node.  The two modules therefore remain one-way composable only after a
separate pointwise envelope comparison and normal-integral proof; this node
does not claim that bridge.
