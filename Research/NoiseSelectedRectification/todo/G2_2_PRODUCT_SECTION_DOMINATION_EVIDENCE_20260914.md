# G2-2 Generic Product Section-Domination Atom

Date: 2026-09-14

Status: **passed as a generic calculation only.** This is not a proof of G2-2, a physical change-of-variables theorem, or an allocated-cell bound.

## Checked Lean Result

`P2ProductSectionDomination.lean` proves `VPSP.P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope`.

For arbitrary measurable spaces with s-finite measures, it assumes `B ⊆ N ×ˢ T0`, a pointwise rectangle envelope `W (a,t) ≤ normalEnvelope a * baseWeight t` on `N ×ˢ T0`, and measurable envelope factors. It concludes the exact ENNReal bound

```text
∫⁻ p in B, W p ∂(μ.prod ν) ≤
  (∫⁻ a in N, normalEnvelope a ∂μ) * (∫⁻ t in T0, baseWeight t ∂ν).
```

The proof compares restricted product measures using `B ⊆ N ×ˢ T0`, applies the pointwise envelope on the full rectangle, then uses `P2ProductRectangleLintegral.lintegral_prod_rectangle_mul`. It imports no NSR-S allocation, slice-charge, chart, or coarea module.

The companion theorem `empty_baseSection_forces_empty_of_sectionControlled` proves that `T0 = ∅` and `B ⊆ N ×ˢ T0` imply `B = ∅`.

## Empty-Section Boundary

For the blueprint model `A = R`, `T = R`, `a0 = 0`, `B = [1,2] × [0,1]`, and `T0 = {t | (0,t) ∈ B} = ∅`, the positive-mass set `B` cannot satisfy `B ⊆ N ×ˢ T0` for any normal window `N`: the companion Lean theorem would force `B = ∅`. Thus this atom does not imply the false arbitrary-Borel own-slice domination excluded by `P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice`.

What remains is a derived geometric redistribution witness that supplies this containment once per charge-bearing selected rectangle, without repeated charge. This calculation supplies neither that witness nor physical COV, a normal Gaussian envelope, or Hausdorff identification.

## Verification

```text
lake build Research.NoiseSelectedRectification.P2ProductSectionDomination
```

completed successfully on 2026-09-14 (2570 jobs). Printed transitive axiom reports:

```text
lintegral_sectionControlled_le_productEnvelope:
  propext, Classical.choice, Quot.sound
empty_baseSection_forces_empty_of_sectionControlled:
  propext, Quot.sound
```

Source SHA-256:

```text
32ca5f30719e5706a45f6c1a3feb4f99b14cd2aa6f25434342793e834467c34d
```

The module is registered in `lakefile.lean` and `scripts/NSRTrustedBoundary.lean`. The registered trusted-boundary audit completed successfully on 2026-09-14 and checked `11169` VPSP declarations.
