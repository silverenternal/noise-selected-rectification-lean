# R7 normalized tagged-measure exhaustion evidence — 2026-09-23

## Scope

For a **fixed** normal window `J`, define the concrete normalized tagged
annulus and target measures by

```lean
r7NormalizedTaggedAnnulusMeasure L beta J n :=
  r7PhysicalNormalizerInv L beta • r7TaggedAnnulusMeasure L beta J n

r7NormalizedTaggedTargetMeasure L beta J :=
  r7PhysicalNormalizerInv L beta • r7TaggedTargetMeasure L beta J
```

Here the raw measures are the literal target-density pushforwards constructed
in `R7TaggedMeasureExhaustion20260923`; the scalar is the reciprocal of the
already verified global physical normalizer.

## Certified statements

`R7NormalizedTaggedMeasureExhaustion20260923.lean` proves:

1. `monotone_r7NormalizedTaggedAnnulusMeasure`: the concrete normalized
   annular measures are increasing in the annulus index.
2. `tendsto_r7NormalizedTaggedAnnulusMeasure_apply`: for every Borel tagged
   event `s`, their masses converge at `atTop` to the mass of the concrete
   normalized tagged target measure on `s`.

The second proof is exactly the raw setwise exhaustion composed with
continuity of multiplication by the finite normalizer reciprocal.  It is a
measure-level, eventwise statement and does not infer any unproved coordinate
identity.

## Explicit boundary

This file does **not** prove a full posterior pushforward under the tagged
coordinate map, convergence between different normal windows, a changing-law
limit, weak convergence, or total-variation convergence.  In particular,
setwise exhaustion of these fixed-`J` constructed target measures is not
labelled as a TV result.

## Focused validation

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7NormalizedTaggedMeasureExhaustion20260923.lean
```

The focused check passed on 2026-09-23.  Its two exported declarations print
only Lean's standard trusted axioms (`propext`, `Classical.choice`, and
`Quot.sound`); no `sorryAx` occurs.
