import Research.NoiseSelectedRectification.N2PeriodicOffFibrePhysicalEnvelope20260926

/-! The factor `1/4` in the actual periodic sheet-tube residual bound is
optimal on that very same physical tube. -/

namespace VPSP.N2PeriodicSharpPhysicalNormalRate20260927

open Filter Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation

noncomputable section

/-- The whole-tube physical normal bound is attained at its endpoint.
This is an actual point of the periodic mixed-codimension map. -/
theorem periodic_sheetTube_normal_quarter_attained :
    ((0 : ℝ), (1 / 2 : ℝ)) ∈ periodicSheetTube ∧
      periodicMixedEnergy (0, (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) ^ 2 / 4 := by
  constructor
  · simp [periodicSheetTube]
  · rw [periodicMixedEnergy_on_sheet]
    norm_num

/-- No coefficient strictly above `1/4` can be a uniform physical normal
energy bound on this actual sheet tube.  Thus a frozen zero-section Gaussian
rate cannot be extended to the entire tube without a rate loss or further
restriction of its physical image. -/
theorem periodic_sheetTube_normal_quarter_is_sharp
    {c : ℝ} (hc : 1 / 4 < c) :
    ∃ z : ℝ × ℝ, z ∈ periodicSheetTube ∧
      periodicMixedEnergy z < c * z.2 ^ 2 := by
  refine ⟨(0, 1 / 2), periodic_sheetTube_normal_quarter_attained.1, ?_⟩
  rw [periodic_sheetTube_normal_quarter_attained.2]
  nlinarith

/-- A strict energy-rate gap defeats every fixed multiplicative envelope as
noise tends to zero.  This scalar lemma keeps the Gaussian argument explicit. -/
private theorem exists_gaussian_rate_gap
    {a b C : ℝ} (hab : a < b) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      C * Real.exp (-b / (2 * epsilon ^ 2)) <
        Real.exp (-a / (2 * epsilon ^ 2)) := by
  let epsilon := Real.sqrt ((b - a) / (2 * (|C| + 1)))
  have hden : 0 < 2 * (|C| + 1) := by positivity
  have harg : 0 < (b - a) / (2 * (|C| + 1)) :=
    div_pos (sub_pos.mpr hab) hden
  have heps : 0 < epsilon := Real.sqrt_pos.2 harg
  have hsq : epsilon ^ 2 = (b - a) / (2 * (|C| + 1)) :=
    Real.sq_sqrt harg.le
  have hratio : b / (2 * epsilon ^ 2) - a / (2 * epsilon ^ 2) = |C| + 1 := by
    have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    calc
      b / (2 * epsilon ^ 2) - a / (2 * epsilon ^ 2) =
          (b - a) / (2 * epsilon ^ 2) := by ring
      _ = |C| + 1 := by
        rw [hsq]
        field_simp [hne]
  have hC : C < Real.exp (|C| + 1) := by
    have hbase : |C| + 1 + 1 ≤ Real.exp (|C| + 1) :=
      Real.add_one_le_exp (|C| + 1)
    have habs : C ≤ |C| := le_abs_self C
    linarith
  refine ⟨epsilon, heps, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hC
    (Real.exp_pos (-b / (2 * epsilon ^ 2)))
  rw [← hratio] at hmul
  rw [← Real.exp_add] at hmul
  convert hmul using 1 <;> congr 1; ring

/-- The true periodic likelihood on the literal physical sheet tube cannot
be bounded by any fixed multiple of a normal Gaussian with rate greater than
the sharp `1/4`.  The witness may depend on noise but its physical point is
always the same endpoint `(0, 1/2)`. -/
theorem periodic_sheetTube_no_uniform_faster_normal_gaussian
    {c : ℝ} (hc : 1 / 4 < c) (C : ℝ) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      C * Real.exp (-(c * (1 / 2 : ℝ) ^ 2) / (2 * epsilon ^ 2)) <
        Real.exp (-(periodicMixedEnergy (0, (1 / 2 : ℝ))) /
          (2 * epsilon ^ 2)) := by
  have hgap : periodicMixedEnergy (0, (1 / 2 : ℝ)) <
      c * (1 / 2 : ℝ) ^ 2 := by
    rw [periodic_sheetTube_normal_quarter_attained.2]
    nlinarith
  exact exists_gaussian_rate_gap hgap

end
end VPSP.N2PeriodicSharpPhysicalNormalRate20260927

#print axioms VPSP.N2PeriodicSharpPhysicalNormalRate20260927.periodic_sheetTube_normal_quarter_attained
#print axioms VPSP.N2PeriodicSharpPhysicalNormalRate20260927.periodic_sheetTube_normal_quarter_is_sharp
#print axioms VPSP.N2PeriodicSharpPhysicalNormalRate20260927.periodic_sheetTube_no_uniform_faster_normal_gaussian
