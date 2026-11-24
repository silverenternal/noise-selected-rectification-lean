# Periodic profile class: physical posterior BL law

Scope: `PeriodicSimpleRootProfile` only. The law is on the original physical plane; it is not a generic NSR-S selected-allocation theorem. The proposed limit is supported on the sheet `y=0`, with the tangential density obtained by integrating `sheetLimit profile (s,u)` in `u` and dividing by the positive `profileSheetFirstCoefficient`.

Proof atoms:

1. For a bounded continuous test `f : ℝ × ℝ → ℝ`, establish a weighted sheet DCT after `(s,u) ↦ (s,εu)`: `sheetScaledDensity profile ε p * f (s,εu)` tends pointwise to `sheetLimit profile p * f (s,0)`. A uniform bound `|f| ≤ M` and `integrable_sheet_gaussian_majorant` dominate.
2. Apply the existing physical change of variables to the product density. This proves the sheet numerator divided by `ε` tends to its explicit tangent integral.
3. Bound the root-box and cemetery weighted numerators by `M` times their positive masses. Their masses divided by `ε` tend to zero by the proven second-order root limit and cemetery gap.
4. Divide by the full evidence divided by `ε`, whose limit is the positive `profileSheetFirstCoefficient`. The result holds for all unit bounded-Lipschitz tests (indeed all bounded continuous tests).

Audit gate: no unproved local-limit hypothesis may enter the final theorem. Keep the physical plane posterior distinct from the separately defined tagged/normal-coordinate law; the isolated branch remains visible only at first correction order.

Verified 2026-09-27: `N3ProfileClassPhysicalPosteriorBL20260927.lean` proves `profileClassPhysicalPosterior_boundedContinuous_limit` for every continuous test with `‖test z‖ ≤ 1`, and `profileClassPhysicalPosterior_unitBL_limit` for the project's unit bounded-Lipschitz predicate. The expectation is defined as the quotient of the actual whole-plane Gaussian-prior likelihood integrals. The sheet weighted DCT, physical coordinate change, weighted three-piece partition, root/cemetery mass domination, and positive-denominator quotient are proved independently. Focused `lake env lean` exits 0; `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`. This does **not** establish the generic NSR-S selected-allocation BL law or a tagged normal-coordinate law.

Density identification is also Lean-proved in the same module: `profileSheetTangentialDensity_explicit` gives the unnormalized density `exp(-s²/2)/(sqrt(2π) sqrt(1+g(s)²))`; `profileSheetProbabilityDensity_explicit` divides by `L_g`; `profileSheetProbabilityDensity_integral_one` proves unit total mass; and `profileClassPhysicalPosterior_unitBL_density_limit` identifies every unit BL expectation with the integral of `test(s,0)` against that named normalized density. The constant-one limiting expectation is exactly one. This is a named probability **density**, not yet a separately packaged Lean `Measure` object.
