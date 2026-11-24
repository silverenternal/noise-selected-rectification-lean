# R4 conventional setwise-TV audit — 2026-09-24

**Superseded for the literal R4 probability laws.** This audit correctly
recorded the then-missing premises and generic Jordan/variation API. The later
`R4ConventionalSetwiseTVBridge20260924` closes the needed probability-density
case directly through event integrals and a positive-set maximizer. The
generic signed/Jordan equivalence remains outside scope, but conventional R4
setwise TV is no longer blocked.

## Status

**Historical status: blocked at phase 04/05 before the direct density bridge.**
The existing theorem `r4DensityTV_le_selected_theta` remains a bound for the
explicit half-real-`L¹` expression only.  It must not be described as a
supremum-over-measurable-events TV bound.

## 00 — exact target

For normalized nonnegative densities `p,q : ℝ → ℝ`, define

```lean
volume.withDensity (fun y => ENNReal.ofReal (p y))
volume.withDensity (fun y => ENNReal.ofReal (q y))
```

and prove that the usual probability-measure setwise distance agrees with
`(1/2) * ∫ ‖p-q‖`.  The desired statement needs all of the following:

1. each `withDensity` measure is a probability measure;
2. the signed difference of those positive measures is the signed density
   difference on the same `volume` reference;
3. its half variation equals the intended supremum over measurable events.

## 01 — completed executable atoms

`R4DensitySignedVariationBridge20260924.lean` is a registered, checked
middleware atom.  It proves:

* `r4SignedDensityHalfVariation_eq_r4DensityTV`: the existing R4 functional
  equals half `VectorMeasure.variation` of
  `volume.withDensityᵥ (p - q)` for arbitrary integrable real `p,q`;
* `r4DensityMeasure_signed_sub_eq`: if `p,q` are **pointwise nonnegative**
  and integrable, their positive `withDensity` measures have exactly that
  signed difference.

The focused Lean replay passed on 2026-09-24.  The atom is intentionally not
registered while the final setwise bridge is absent.

## 02 — semantic obstruction in the current R4 theorem

The hypotheses of `R4BranchAdaptedDensityTVBound20260924` include measurable,
bounded, globally Hölder `ρ`, positivity at `0`, and a local small-contact
condition.  They do **not** include `∀ x, 0 ≤ ρ x`.  Thus they do not imply

```lean
0 ≤ ρ (δ * y) * h m n L y
```

for every `y`.  Since `h` is positive, a bounded Hölder prior can be positive
at both contact values and negative away from them.  Therefore the literal raw
expression divided by its normalizer is not known to be a nonnegative density,
and `volume.withDensity (ENNReal.ofReal ...)` would discard its negative part.
It cannot represent the current raw normalized expression.

The selected-contact expression can obtain pointwise nonnegativity from its
contact-value lower bound, but that alone cannot turn the two sides into a
pair of probability measures.

## 03 — Mathlib API result

Mathlib supplies both relevant but distinct notions:

* `VectorMeasure.variation` of the real signed density measure; this gives the
  exact checked half-`L¹` identity used by the middleware atom;
* `SignedMeasure.totalVariation` of `μ.toSignedMeasure - ν.toSignedMeasure`,
  expressed through its Jordan decomposition.

The available checked lemmas identify the variation of `μ.toSignedMeasure`
only for a positive measure (`Measure.variation_toSignedMeasure`).  A search
of the installed Mathlib source found no theorem identifying
`VectorMeasure.variation s` with `SignedMeasure.totalVariation s` for an
arbitrary signed measure, and no library definition/theorem for the required
supremum over measurable events.  This is a real remaining formal bridge, not
a name change.

## 04 — blocked requirements

To close conventional setwise TV, one must first either add and consume a
literal global prior-nonnegativity hypothesis (or replace the raw expression
with a separately proved nonnegative physical likelihood), then prove its
normalizer mass is exactly one after division.  Independently, one must prove
or import the signed-measure theorem connecting the Jordan total-variation
mass to the chosen supremum-over-events definition.  Only then may the
half-`L¹` R4 bound be promoted to conventional setwise TV.

## 05 — registration decision

The scoped signed-variation middleware is registered and included in the
15,048-declaration trusted replay.  The conventional setwise endpoint remains
blocked: registration of its valid predecessor is not evidence for the absent
global nonnegativity and supremum-over-events identification.
