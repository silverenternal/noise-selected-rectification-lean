# R7 tagged-coordinate measure exhaustion — evidence (2026-09-23)

## Scope

For each fixed Borel normal window `J`, this atom constructs actual measures on
`((ℝ × ℝ) × ℝ)` rather than inferring a coordinate law from their total mass:

```lean
r7TaggedAnnulusMeasure L beta J n :=
  Measure.map squareSignJointMap
    ((r7TargetJointMeasure L beta J).restrict (r7TargetSquareAnnulusNat n))

r7TaggedTargetMeasure L beta J :=
  Measure.map squareSignJointMap (r7TargetJointMeasure L beta J)
```

## Certified results

`R7TaggedMeasureExhaustion20260923.lean` proves:

1. `monotone_r7TaggedAnnulusMeasure`: the finite tagged annulus measures are
   monotone in `n`.
2. `r7TaggedAnnulusMeasure_eq_twoTaggedBranches`: every such measure is the
   exact sum of the already certified positive and negative tagged branch
   images.
3. `tendsto_r7TaggedAnnulusMeasure_apply`: for every **Borel** tagged event
   `s`, the numerical measures converge:

   ```lean
   Tendsto (fun n => r7TaggedAnnulusMeasure L beta J n s) atTop
     (𝓝 (r7TaggedTargetMeasure L beta J s))
   ```

The proof applies `tendsto_measure_iUnion_atTop` to
`squareSignJointMap ⁻¹' s ∩ r7TargetSquareAnnulusNat n`.  The union is the
preimage event intersected with `zeroXFibreᶜ`; the separately certified
product-density nullity of `zeroXFibre` turns this into the complete target
pushforward.

## Boundary

This is setwise monotone exhaustion of explicitly defined finite-window raw
measures.  It does **not** assert total variation convergence, a probability
law unless a separately verified normalization is applied, an unbounded normal
window, or a physical posterior coordinate theorem.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7TaggedMeasureExhaustion20260923.lean
```

passed on 2026-09-23.  The printed axiom reports for all three exported
theorems contain only `propext`, `Classical.choice`, and `Quot.sound`; there is
no `sorryAx`.
