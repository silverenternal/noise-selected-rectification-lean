# G2-2 cross-type derivative RN calibration audit (2026-09-23)

## Kernel-checked result

`G2_2CrossTypeRNCalibration20260923.lean` closes the codomain of the actual
rank-selected Euclidean derivative by the already verified isometric maps

\[
 \operatorname{range} Df_x\times\ker D(\mathrm{residual})_x
 \longrightarrow N_x\times\ker Df_x\longrightarrow E.
\]

The resulting ambient endomorphism has metric determinant

\[
 \operatorname{normDet}(L_x)=\operatorname{normalGramFactor}
 (\operatorname{submersionNormalRestriction}(f,x)),
\]

and its inverse has metric determinant exactly the reciprocal.  Both theorem
closures contain only `propext`, `Classical.choice`, and `Quot.sound`.
Focused replay:

```text
lake env lean Research/NoiseSelectedRectification/G2_2CrossTypeRNCalibration20260923.lean
```

passed on 2026-09-23.

## Consequence for the requested calibration

For Euclidean target product volume, the correct linear change-of-variables
normalization is source density `normalGramFactor`, equivalently target RN
density `normalGramFactor⁻¹` when pushing unweighted ambient volume forward.
The preceding `WithLp.ofLp` conversion is volume preserving, so it introduces
no additional factor.  This fixes both the direction and the coefficient of
the derivative contribution; an unweighted equality is generally false.

## Exact remaining obstruction

The G2-2 product bridge quantifies over arbitrary `normalMeasure` and
`tangentMeasure`.  NSR-S presently supplies neither definitions of these
measures as the relevant intrinsic Lebesgue/Hausdorff measures nor a theorem
identifying their product with the raw Euclidean product volume.  The new
determinant theorem cannot prove

```lean
Measure.map transport (volume.restrict C) =
  (normalMeasure.prod tangentMeasure).restrict productCell
```

for arbitrary measures: even after the Gram correction its right side needs a
separate measure-selection/calibration premise.  Set-level coordinate-image
equalities and local C¹ inverse agreement do not determine that premise.

The next admissible atom is therefore a theorem with an explicit calibrated
product-volume hypothesis (or concrete definitions and a proved product
Lebesgue/Hausdorff identity), followed by the existing weighted transport
interface.  This audit does not promote the conditional result to G2-2 or
NSR-S completion.
