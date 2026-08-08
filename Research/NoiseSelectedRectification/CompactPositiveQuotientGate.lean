import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Compact positive quotient gate

This module isolates the deterministic compact-cylinder estimate needed before
the positive posterior quotient can instantiate `IsPicardLindelof`.

The hypotheses are deliberately below the quotient level: continuity and
strict positivity of a scalar denominator, plus norm and Lipschitz bounds for
the numerator and denominator.  The quotient Lipschitz estimate is derived,
not assumed.
-/

namespace VPSP.CompactPositiveQuotientGate

open Set
open scoped NNReal

noncomputable section

variable {X V : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scalar division of a vector numerator by a real denominator. -/
def positiveQuotient (numerator : X → V) (denominator : X → ℝ) (x : X) : V :=
  (denominator x)⁻¹ • numerator x

/-- A continuous pointwise-positive denominator on a nonempty compact set has
a uniform strictly positive lower bound.  The witness is the attained
minimum, represented as a nonnegative real for later Lipschitz constants. -/
theorem exists_nnreal_uniform_positive_lower_bound
    {s : Set X} {denominator : X → ℝ}
    (hs : IsCompact s) (hne : s.Nonempty)
    (hcontinuous : ContinuousOn denominator s)
    (hpositive : ∀ x ∈ s, 0 < denominator x) :
    ∃ m : ℝ≥0, 0 < m ∧ ∀ x ∈ s, (m : ℝ) ≤ denominator x := by
  obtain ⟨x0, hx0, hmin⟩ := hs.exists_isMinOn hne hcontinuous
  let m : ℝ≥0 := ⟨denominator x0, (hpositive x0 hx0).le⟩
  refine ⟨m, ?_, ?_⟩
  · exact_mod_cast hpositive x0 hx0
  · intro x hx
    exact hmin hx

/-- Inversion of a denominator bounded below by `m>0` is explicitly
Lipschitz.  This is the nonlinear scalar ingredient in the quotient bound. -/
theorem denominator_inv_lipschitzOnWith
    {s : Set X} {denominator : X → ℝ} {m Ld : ℝ≥0}
    (hm : 0 < m)
    (hlower : ∀ x ∈ s, (m : ℝ) ≤ denominator x)
    (hdenominator : LipschitzOnWith Ld denominator s) :
    LipschitzOnWith (Ld / (m * m)) (fun x => (denominator x)⁻¹) s := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdx : 0 < denominator x := hmR.trans_le (hlower x hx)
  have hdy : 0 < denominator y := hmR.trans_le (hlower y hy)
  rw [dist_inv_inv₀ hdx.ne' hdy.ne']
  have hdist := hdenominator.dist_le_mul x hx y hy
  have hproduct : ((m * m : ℝ≥0) : ℝ) ≤
      ‖denominator x‖ * ‖denominator y‖ := by
    rw [Real.norm_of_nonneg hdx.le, Real.norm_of_nonneg hdy.le]
    exact mul_le_mul (hlower x hx) (hlower y hy) (by positivity) hdx.le
  calc
    dist (denominator x) (denominator y) /
          (‖denominator x‖ * ‖denominator y‖) ≤
        ((Ld : ℝ) * dist x y) / ((m * m : ℝ≥0) : ℝ) :=
      div_le_div₀ (mul_nonneg (by positivity) dist_nonneg) hdist
        (by positivity) hproduct
    _ = ((Ld / (m * m) : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_div, NNReal.coe_mul]
      ring

omit [PseudoMetricSpace X] in
/-- The quotient norm is controlled by the numerator bound divided by the
positive denominator floor. -/
theorem norm_positiveQuotient_le
    {s : Set X} {numerator : X → V} {denominator : X → ℝ} {m M : ℝ≥0}
    (hm : 0 < m)
    (hlower : ∀ x ∈ s, (m : ℝ) ≤ denominator x)
    (hnumerator : ∀ x ∈ s, ‖numerator x‖ ≤ (M : ℝ))
    {x : X} (hx : x ∈ s) :
    ‖positiveQuotient numerator denominator x‖ ≤ ((M / m : ℝ≥0) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdx : 0 < denominator x := hmR.trans_le (hlower x hx)
  have hinv : (denominator x)⁻¹ ≤ ((m : ℝ))⁻¹ :=
    inv_anti₀ hmR (hlower x hx)
  rw [positiveQuotient, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hdx]
  calc
    (denominator x)⁻¹ * ‖numerator x‖ ≤
        ((m : ℝ))⁻¹ * ‖numerator x‖ :=
      mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ ≤ ((m : ℝ))⁻¹ * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (hnumerator x hx) (inv_nonneg.mpr hmR.le)
    _ = ((M / m : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_div]
      ring

/-- Explicit quotient Lipschitz gate.  If `N` is `Ln`-Lipschitz and bounded by
`M`, while `D` is `Ld`-Lipschitz and bounded below by `m>0`, then

`N/D` is `(Ln/m + M*Ld/m^2)`-Lipschitz.

No regularity of the quotient is assumed. -/
theorem positiveQuotient_lipschitzOnWith
    {s : Set X} {numerator : X → V} {denominator : X → ℝ}
    {m M Ln Ld : ℝ≥0}
    (hm : 0 < m)
    (hlower : ∀ x ∈ s, (m : ℝ) ≤ denominator x)
    (hnorm : ∀ x ∈ s, ‖numerator x‖ ≤ (M : ℝ))
    (hnumerator : LipschitzOnWith Ln numerator s)
    (hdenominator : LipschitzOnWith Ld denominator s) :
    LipschitzOnWith (Ln / m + M * Ld / (m * m))
      (positiveQuotient numerator denominator) s := by
  have hinverse := denominator_inv_lipschitzOnWith hm hlower hdenominator
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdx : 0 < denominator x := hmR.trans_le (hlower x hx)
  have hinv : (denominator x)⁻¹ ≤ ((m : ℝ))⁻¹ :=
    inv_anti₀ hmR (hlower x hx)
  have hnumdist := hnumerator.dist_le_mul x hx y hy
  have hinvdist := hinverse.dist_le_mul x hx y hy
  have hfirst :
      ‖(denominator x)⁻¹ • (numerator x - numerator y)‖ ≤
        ((Ln / m : ℝ≥0) : ℝ) * dist x y := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdx,
      ← dist_eq_norm]
    calc
      (denominator x)⁻¹ * dist (numerator x) (numerator y) ≤
          ((m : ℝ))⁻¹ * dist (numerator x) (numerator y) :=
        mul_le_mul_of_nonneg_right hinv dist_nonneg
      _ ≤ ((m : ℝ))⁻¹ * ((Ln : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hnumdist (inv_nonneg.mpr hmR.le)
      _ = ((Ln / m : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_div]
        ring
  have hsecond :
      ‖((denominator x)⁻¹ - (denominator y)⁻¹) • numerator y‖ ≤
        ((M * Ld / (m * m) : ℝ≥0) : ℝ) * dist x y := by
    rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    calc
      dist (denominator x)⁻¹ (denominator y)⁻¹ * ‖numerator y‖ ≤
          (((Ld / (m * m) : ℝ≥0) : ℝ) * dist x y) * ‖numerator y‖ :=
        mul_le_mul_of_nonneg_right hinvdist (norm_nonneg _)
      _ ≤ (((Ld / (m * m) : ℝ≥0) : ℝ) * dist x y) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left (hnorm y hy)
          (mul_nonneg (by positivity) dist_nonneg)
      _ = ((M * Ld / (m * m) : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_div, NNReal.coe_mul]
        ring
  rw [dist_eq_norm]
  calc
    ‖positiveQuotient numerator denominator x -
        positiveQuotient numerator denominator y‖ =
        ‖(denominator x)⁻¹ • (numerator x - numerator y) +
          ((denominator x)⁻¹ - (denominator y)⁻¹) • numerator y‖ := by
      unfold positiveQuotient
      congr 1
      module
    _ ≤ ‖(denominator x)⁻¹ • (numerator x - numerator y)‖ +
          ‖((denominator x)⁻¹ - (denominator y)⁻¹) • numerator y‖ :=
      norm_add_le _ _
    _ ≤ ((Ln / m : ℝ≥0) : ℝ) * dist x y +
          ((M * Ld / (m * m) : ℝ≥0) : ℝ) * dist x y :=
      add_le_add hfirst hsecond
    _ = ((Ln / m + M * Ld / (m * m) : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_add]
      ring

/-- Compact-set package: compactness and denominator continuity produce the
positive floor, after which the explicit quotient norm and Lipschitz bounds
follow from lower-level numerator/denominator data. -/
theorem exists_positive_floor_and_quotient_bounds
    {s : Set X} {numerator : X → V} {denominator : X → ℝ}
    {M Ln Ld : ℝ≥0}
    (hs : IsCompact s) (hne : s.Nonempty)
    (hcontinuous : ContinuousOn denominator s)
    (hpositive : ∀ x ∈ s, 0 < denominator x)
    (hnorm : ∀ x ∈ s, ‖numerator x‖ ≤ (M : ℝ))
    (hnumerator : LipschitzOnWith Ln numerator s)
    (hdenominator : LipschitzOnWith Ld denominator s) :
    ∃ m : ℝ≥0, 0 < m ∧
      (∀ x ∈ s,
        ‖positiveQuotient numerator denominator x‖ ≤ ((M / m : ℝ≥0) : ℝ)) ∧
      LipschitzOnWith (Ln / m + M * Ld / (m * m))
        (positiveQuotient numerator denominator) s := by
  obtain ⟨m, hm, hlower⟩ := exists_nnreal_uniform_positive_lower_bound
    hs hne hcontinuous hpositive
  refine ⟨m, hm, ?_, ?_⟩
  · intro x hx
    exact norm_positiveQuotient_le hm hlower hnorm hx
  · exact positiveQuotient_lipschitzOnWith
      hm hlower hnorm hnumerator hdenominator

end

end VPSP.CompactPositiveQuotientGate

#print axioms VPSP.CompactPositiveQuotientGate.exists_nnreal_uniform_positive_lower_bound
#print axioms VPSP.CompactPositiveQuotientGate.denominator_inv_lipschitzOnWith
#print axioms VPSP.CompactPositiveQuotientGate.norm_positiveQuotient_le
#print axioms VPSP.CompactPositiveQuotientGate.positiveQuotient_lipschitzOnWith
#print axioms VPSP.CompactPositiveQuotientGate.exists_positive_floor_and_quotient_bounds
