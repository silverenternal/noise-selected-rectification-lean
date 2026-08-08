import Research.NoiseSelectedRectification.P1CompactKernelEnvelope

/-!
# Compact geometry for the P1 escaping posterior

The evidence lower bound for the P1 construction is not enough by itself: a
diverging normalizer only proves posterior escape after every fixed compact
region has a noise-uniform numerator bound.  This module supplies that missing
geometric half for the *declared nonlinear map*

`F(x) = exp(-x² / 2) sin(pi x)`.

It uses a finite, half-open nearest-integer cell decomposition.  On each cell
the elementary lower sine bound gives a genuine residual lower slope; the
translated Gaussian kernel bound then controls the compact posterior
numerator.  Thus no discrete local-coefficient approximation is substituted
for the actual Lebesgue posterior density.
-/

namespace VPSP.P1CompactGeometry

open MeasureTheory ProbabilityTheory
open scoped NNReal
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P1EscapingPosteriorModel
open VPSP.P1CompactKernelEnvelope

noncomputable section

/-- Half-open nearest-integer cell.  The `Ico` convention makes the cells
exactly disjoint and agrees with `round x = floor (x + 1/2)`, including the
tie points. -/
def compactCell (n : ℤ) : Set ℝ :=
  Set.Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)

/-- Compact numerator cell obtained by intersecting the `n`-th nearest-root
cell with the fixed source compact set. -/
def compactRestrictedCell (M : ℕ) (n : ℤ) : Set ℝ :=
  Set.Icc (-(M : ℝ)) (M : ℝ) ∩ compactCell n

theorem compactCell_measurable (n : ℤ) : MeasurableSet (compactCell n) := by
  unfold compactCell
  exact measurableSet_Ico

theorem compactRestrictedCell_measurable (M : ℕ) (n : ℤ) :
    MeasurableSet (compactRestrictedCell M n) := by
  unfold compactRestrictedCell
  exact measurableSet_Icc.inter (compactCell_measurable n)

/-- Membership of a nearest-root cell gives the exact half-unit displacement
bound required by the lower sine inequality. -/
theorem mem_compactCell_abs_le (n : ℤ) (x : ℝ) (hx : x ∈ compactCell n) :
    |x - (n : ℝ)| ≤ 1 / 2 := by
  rw [compactCell, Set.mem_Ico] at hx
  rw [abs_le]
  constructor <;> linarith

/-- Different nearest-root cells are genuinely disjoint, not merely
almost-everywhere disjoint. -/
theorem compactCell_disjoint (n m : ℤ) (hne : n ≠ m) :
    Disjoint (compactCell n) (compactCell m) := by
  rw [Set.disjoint_left]
  intro x hxn hxm
  rw [compactCell, Set.mem_Ico] at hxn hxm
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · have hgap : n + 1 ≤ m := Int.add_one_le_iff.mpr hnm
    have hgapreal : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgap
    linarith
  · have hgap : m + 1 ≤ n := Int.add_one_le_iff.mpr hmn
    have hgapreal : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgap
    linarith

/-- The explicit rounding convention selects a cell containing every real
point. -/
theorem round_mem_compactCell (x : ℝ) : x ∈ compactCell (round x) := by
  rw [compactCell, Set.mem_Ico, round_eq]
  have hfloor : ((⌊x + 1 / 2⌋ : ℤ) : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hlt : x + 1 / 2 < ((⌊x + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

/-- A point in `[-M,M]` rounds to one of the finitely many cells indexed by
the integer interval `[-M,M]`. -/
theorem round_mem_compactIndex (M : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) :
    round x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
  rw [Finset.mem_Icc]
  rw [round_eq]
  have hlow : -(M : ℝ) ≤ x := hx.1
  have hupp : x ≤ (M : ℝ) := hx.2
  constructor
  · apply Int.le_floor.mpr
    simp only [Int.cast_neg, Int.cast_natCast]
    linarith
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith

/-- The compact source interval has a finite exact cover by nearest-root
cells.  This is the point at which compactness is used; the escaping evidence
proof deliberately used an independent growing collection of windows. -/
theorem compactCover (M : ℕ) :
    Set.Icc (-(M : ℝ)) (M : ℝ) ⊆
      ⋃ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), compactCell n := by
  intro x hx
  refine Set.mem_iUnion₂.2 ⟨round x, round_mem_compactIndex M x hx, ?_⟩
  exact round_mem_compactCell x

/-- On a bounded nearest-root cell, the *actual* nonlinear residual has a
uniform positive lower slope.  This is not a local Taylor surrogate: it uses
the exact exponential factor and the quantitative sine inequality on the
entire cell. -/
theorem actual_residual_lower (R x : ℝ) (n : ℤ)
    (hR : 0 ≤ R) (hx : |x| ≤ R) (hdelta : |x - (n : ℝ)| ≤ 1 / 2) :
    (2 * Real.exp (-(R ^ 2) / 2)) * |x - (n : ℝ)| ≤ |escapingForward x| := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hR]
    exact hx
  have hexp : Real.exp (-(R ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) := by
    apply Real.exp_le_exp_of_le
    nlinarith
  have hpdelta : |Real.pi * (x - (n : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |x - (n : ℝ)| ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hdelta Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin_raw := Real.mul_abs_le_abs_sin hpdelta
  have hsin : 2 * |x - (n : ℝ)| ≤ |Real.sin (Real.pi * (x - (n : ℝ)))| := by
    calc
      2 * |x - (n : ℝ)| = (2 / Real.pi) * |Real.pi * (x - (n : ℝ))| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp
      _ ≤ |Real.sin (Real.pi * (x - (n : ℝ)))| := hsin_raw
  have hsin_eq : Real.sin (Real.pi * x) =
      (-1 : ℝ) ^ n * Real.sin (Real.pi * (x - (n : ℝ))) := by
    rw [show Real.pi * x = Real.pi * (x - (n : ℝ)) + (n : ℝ) * Real.pi by ring]
    exact Real.sin_add_int_mul_pi _ n
  unfold escapingForward
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hsin_eq, abs_mul]
  have hsign : |(-1 : ℝ) ^ n| = 1 := by
    rw [abs_zpow]
    simp
  rw [hsign, one_mul]
  calc
    (2 * Real.exp (-(R ^ 2) / 2)) * |x - (n : ℝ)| =
        Real.exp (-(R ^ 2) / 2) * (2 * |x - (n : ℝ)|) := by ring
    _ ≤ Real.exp (-(R ^ 2) / 2) * |Real.sin (Real.pi * (x - (n : ℝ)))| :=
      mul_le_mul_of_nonneg_left hsin (Real.exp_nonneg _)
    _ ≤ Real.exp (-(x ^ 2) / 2) * |Real.sin (Real.pi * (x - (n : ℝ)))| :=
      mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

/-- Each compact cell has a true noise-uniform numerator bound.  The only
factor depending on the source compact is its explicitly displayed residual
slope; no denominator bound or implicit branch truncation is used. -/
theorem compactRestrictedCell_integral_le (M : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (n : ℤ) :
    ∫ x in compactRestrictedCell M n, escapingUnnormalizedDensity epsilon x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹ := by
  let b : ℝ := 2 * Real.exp (-((M : ℝ) ^ 2) / 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hC : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  apply setIntegral_le_shifted_linear_likelihood hepsilon hb hC
    (compactRestrictedCell M n) (compactRestrictedCell_measurable M n)
    (escapingUnnormalizedDensity epsilon)
    (escapingUnnormalizedDensity_integrable hepsilon).integrableOn
  intro x hx
  have hxcompact : x ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := hx.1
  have hxcell : x ∈ compactCell n := hx.2
  have hbound : |x| ≤ (M : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hxcompact.1, hxcompact.2]
  have hdelta : |x - (n : ℝ)| ≤ 1 / 2 := mem_compactCell_abs_le n x hxcell
  have hres : b * |x - (n : ℝ)| ≤ |escapingForward x| := by
    dsimp [b]
    exact actual_residual_lower (M : ℝ) x n (by positivity) hbound hdelta
  exact escapingUnnormalizedDensity_le_linear_envelope hepsilon hb hres

/-- A fixed compact numerator is bounded independently of the positive noise
level.  The finite sum is intentionally retained in its geometric form; later
non-tightness uses this fixed value against the separately certified linear
evidence growth. -/
theorem compact_numerator_uniform_bound (M : ℕ) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∫ x in Set.Icc (-(M : ℝ)) (M : ℝ), escapingUnnormalizedDensity epsilon x ≤
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹) := by
  classical
  let t : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let s : ℤ → Set ℝ := compactRestrictedCell M
  have hcover : Set.Icc (-(M : ℝ)) (M : ℝ) = ⋃ n ∈ t, s n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (compactCover M hx)
      exact Set.mem_iUnion₂.2 ⟨n, hn, ⟨hx, hxn⟩⟩
    · intro hx
      obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hx
      exact hxn.1
  have hmeas : ∀ i ∈ t, MeasurableSet (s i) := by
    intro i hi
    exact compactRestrictedCell_measurable M i
  have hpair : Set.Pairwise (↑t) (Function.onFun Disjoint s) := by
    intro i hi j hj hij
    apply Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    exact compactCell_disjoint i j hij
  have hint : ∀ i ∈ t, IntegrableOn (escapingUnnormalizedDensity epsilon) (s i) := by
    intro i hi
    exact (escapingUnnormalizedDensity_integrable hepsilon).integrableOn
  have hunion := integral_biUnion_finset t hmeas hpair hint
  have hsum : ∑ i ∈ t, ∫ x in s i, escapingUnnormalizedDensity epsilon x ≤
      ∑ _i ∈ t, (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹ := by
    apply Finset.sum_le_sum
    intro i hi
    exact compactRestrictedCell_integral_le M hepsilon i
  calc
    ∫ x in Set.Icc (-(M : ℝ)) (M : ℝ), escapingUnnormalizedDensity epsilon x =
        ∫ x in ⋃ n ∈ t, s n, escapingUnnormalizedDensity epsilon x := by rw [hcover]
    _ = ∑ i ∈ t, ∫ x in s i, escapingUnnormalizedDensity epsilon x := hunion
    _ ≤ ∑ _i ∈ t, (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹ := hsum
    _ = (t.card : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * Real.exp (-((M : ℝ) ^ 2) / 2))⁻¹) := by
      rw [Finset.sum_const, nsmul_eq_mul]

end

end VPSP.P1CompactGeometry

#print axioms VPSP.P1CompactGeometry.actual_residual_lower
#print axioms VPSP.P1CompactGeometry.compactRestrictedCell_integral_le
#print axioms VPSP.P1CompactGeometry.compact_numerator_uniform_bound
