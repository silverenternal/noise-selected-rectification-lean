# N1 affine normalized intrinsic cylinder budget blueprint (2026-09-24)

## Literal objects

- Physical law: `affineExplicitNormalizedPhysicalMeasure qPhysical`.
- Raw weight: `affineExplicitFibrewisePhysicalWeight qPhysical`.
- Normalizer: `affineExplicitPhysicalNormalizer qPhysical = ofReal pi`.
- Cylinder: `affineExplicitProductChart qPhysical ⁻¹' (Icc (-R) R ×ˢ univ)`.
- Pair cells: `affineTangentGaussianPhysicalPairCell qPhysical R A hnonescape hne p`.
- Intrinsic target: the existing `intrinsicMeasure qIntrinsic ... zeroFibre`.

No centre, chart, weight, allocation, pair index, or intrinsic measure is
replaced during composition.

## Dependency path

1. The pair-cell union is definitionally transported to the literal cylinder.
2. The coefficient-free theorem bounds its translated-raw mass by
   `affineUniformNormalDeterminantConstant R * intrinsicMeasure ... zeroFibre`.
3. The normalized-event middleware divides this same raw mass by the proved
   exact normalizer `ofReal pi`.
4. Measure monotonicity gives the same budget for every finite pair head.
5. The exact first-coordinate marginal replaces the full-cylinder probability
   by its standard-Gaussian `Icc (-R) R` integral.

## Intended checked claims

- full normalized cylinder probability is intrinsically controlled;
- every literal finite pair head has the same uniform control;
- the standard-Gaussian interval mass has the same intrinsic upper bound.

## Semantic boundary

These are results for the explicit translated-raw affine probability law.
They do not identify that law with the live selected inverse-COV posterior.
The theorem is an upper bound on a normalized physical probability, not an
equality between physical and intrinsic measures.
