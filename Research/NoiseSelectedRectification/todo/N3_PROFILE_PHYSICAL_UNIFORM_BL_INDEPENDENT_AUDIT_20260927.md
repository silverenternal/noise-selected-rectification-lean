# Independent audit: profile-class physical dual BL rate (2026-09-27)

## Scope and verdict

Audited `N3ProfilePhysicalUniformBLRate20260927.lean`,
`N3ProfilePhysicalSharpBLWitness20260927.lean`, their cited predecessors,
and Corollary `cor:profile-class-bl-linear-witness` in
`manuscript/second_stage_periodic/profile_class_core.tex`. The theorem is
**proved for the explicit `PeriodicSimpleRootProfile` physical posterior**, with
the product metric on `ℝ × ℝ` used by Lean. The proof gives a genuine
profile-dependent `Θ(ε)` dual unit-BL bound, rather than a collection of
test-dependent eventual estimates. No selected-cell identification, `W₁`
rate, or physical posterior total-variation rate follows from it.

## Claim-to-evidence audit

| Check | Direct evidence and assessment |
|---|---|
| Test class and supremum | `IsUnitBoundedLipschitz` in `P1StratifiedTaggedPosteriorLaw.lean` is exactly pointwise `‖f z‖ ≤ 1` plus `LipschitzWith 1`. `physicalUnitBLDiscrepancySet` contains the absolute expectation difference for precisely these tests; `physicalUnitBLDistance` is its real `sSup`. The proof establishes nonemptiness and bounded-above before `le_csSup`/`csSup_le`, avoiding a default-supremum loophole. |
| Uniform quantifier order | `physicalWeightedNumerator_eventual_uniform_secondOrder_bound` and `profileClassPhysicalPosterior_eventual_uniformBL_density_linear_bound` both state `∀ᶠ ε, ∀ test, IsUnitBoundedLipschitz test → ...`. Root/cemetery estimates and the sheet quotient majorant choose no test-dependent small-noise threshold. The lower and upper events are intersected in `physicalUnitBLDistance_eventual_theta_linear`. |
| Upper constant | The common sheet quotient bound is `2∫sheetQuotientMajorant`; after multiplying by the Gaussian normalizer, the numerator error constant is `2c₂Q + A_g + 2`. The evidence error constant is `A_g + 1`, and `E_g(ε)/ε > L_g/2` eventually. The resulting `C_g = 2(C_N+C_E)/L_g` is finite and strictly positive. Its value need not be optimal. |
| Lower constant | `arctanNormalTest(s,y)=arctan(y)/2` is unit bounded and unit Lipschitz; it vanishes on the sheet and equals `π/8` at every root `(r+nP,1)`. The verified first-variation theorem gives expectation divided by `ε` tending to `π A_g/(8L_g)>0`; half this value gives `π A_g/(16L_g) ε` eventually. |
| Normalization | `profileClassPhysicalPosteriorExpectation` is the quotient of the genuine whole-plane weighted and unweighted *unnormalized* Gaussian-density integrals. `profileClassPhysicalPosteriorExpectation_normalized` multiplies both by the same positive `standardGaussianNormalizingConstant 2`. `profileSheetProbabilityDensity_integral_one` and `profileSheetLimit_eq_probabilityDensityExpectation` identify the limiting probability law. |
| Physical allocation | The numerator partition uses `profileClassSheetStrip`, the literal union of `profileClassRootBox profile ρ r n`, and the complement of `profileClassPhysicalRegion profile ρ`. Its `ρ` comes from `exists_profileClassPhysicalRootUnionMass_secondOrder_limit`; the same `ρ` is used for the three-piece identity and root/cemetery bounds. These match the manuscript's `S`, `I_ρ`, and `Z_ρ`. |
| Generality boundary | Only the specified periodic simple-root class is covered. The proof does not replace physical root boxes with opaque canonical selected cells. Discrete root-label `ℓ¹` convergence elsewhere does not yield total-variation convergence of the continuous ambient posterior to a singular atomic law. The BL proof does not control unbounded 1-Lipschitz tests, so it establishes no `W₁` rate. |

## Manuscript precision item

Corollary 2.7 writes `Lip(f)≤1` on `ℝ²` without naming the metric. Lean's
`ℝ × ℝ` product metric is the **maximum coordinate metric**. If the manuscript
intends the ordinary Euclidean metric, the dual test class is different: a
Euclidean-unit-Lipschitz function need not be unit Lipschitz for the maximum
metric. In fact `d_∞ ≤ d₂ ≤ √2 d_∞`, so the corresponding dual distances
satisfy `d_BL,∞ ≤ d_BL,2 ≤ √2 d_BL,∞` by rescaling Euclidean-unit tests by
`1/√2`. Thus the same `Θ(ε)` rate follows mathematically for the Euclidean
class, and the arctangent witness works for both metrics. However, the current
Lean supremum declaration
directly certifies the maximum-metric version only. State the maximum metric
in the manuscript or add an explicit metric-comparison bridge before saying
the formal supremum is *definitionally* the Euclidean `d_BL`. This is a
**precision/open formalization item**, not a counterexample to the stated
`Θ(ε)` mathematical rate.

## Reproduction and trusted boundary

From repository root:

```text
lake build Research.NoiseSelectedRectification.N3ProfilePhysicalUniformBLRate20260927
Build completed successfully (8828 jobs).
```

The module's `#print axioms` output for
`profileClassPhysicalPosterior_eventual_uniformBL_linear_bound`,
`profileClassPhysicalPosterior_eventual_uniformBL_density_linear_bound`, and
`physicalUnitBLDistance_eventual_theta_linear` lists only `propext`,
`Classical.choice`, and `Quot.sound`. The imported witness module's printed
first-order witness and lower-bound declarations have the same trusted
boundary. No `sorry`, `admit`, or user axiom occurs in the two audited source
files. This focused build verifies the claim but is not a fresh full-repository
build or independent publication priority audit.
