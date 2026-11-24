# N1 live measure-COV subset interface blueprint (2026-09-24)

## Audit result

The aligned inverse-COV route combines two different ingredients:

1. a nonlinear selected inverse theorem stated as one integral identity on
   one fixed cell and one fixed Gaussian weight;
2. a frozen linear global weighted pushforward to the dependent
   normal-by-tangent product.

The second ingredient is measure-level.  The first is not.  Their registered
composition therefore concludes only equality of the two whole-cell masses.
Its conclusion cannot be definitionally or propositionally instantiated as
the desired `Measure.map` equality.

## Minimal missing family

Keep the exact objects from
`N1AffineVariableCorrectionNormalizedTransport20260924` and require, for
every measurable selected-product set `S`,

```text
correctedExplicitMeasure (selectedMap ⁻¹' S)
  = liveSelectedMeasure S.
```

Given measurability of the same literal `selectedMap`, this family is
equivalent to

```text
Measure.map selectedMap correctedExplicitMeasure = liveSelectedMeasure.
```

It is minimal in the extensional sense: measure equality is determined by
values on measurable sets, and no nonmeasurable-set obligations are added.

## Producer target

The module proves:

1. the exact equivalence between the measurable-subset family and the missing
   pushforward equality;
2. composition of that family with the already proved normalized transport;
3. the `univ` projection, showing explicitly that the current total-mass
   theorem supplies only one member of the required family.

## Remaining nonlinear middleware

To produce the family from the existing inverse-COV theorem, for every
measurable `S` one must rerun the nonlinear COV on

`P.cell ∩ selectedMap ⁻¹' S`

and prove that its canonical product representative is exactly

`affineAlignedSelectedProductCell P ∩ S`.

The source/window containments and physical integrability should inherit by
subset.  The exact product-cell identity and inheritance of the derivative
coordinate integrability are the first concrete middleware obligations; they
are not conclusions of the currently registered aligned theorem.
