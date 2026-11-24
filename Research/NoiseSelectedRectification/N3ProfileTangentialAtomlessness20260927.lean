import Mathlib

/-! The tangential projection of any planar density remains atomless.  This
is the measure-theoretic obstruction to upgrading the profile-class signed
first variation to total-variation convergence: its limit has positive root
atoms, whereas both finite-noise and sheet marginals have none. -/

namespace VPSP.N3ProfileTangentialAtomlessness20260927

open MeasureTheory Set
open scoped ENNReal

theorem volume_vertical_line_zero (a : ℝ) :
    (volume : Measure (ℝ × ℝ)) ({a} ×ˢ (Set.univ : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  simp

theorem map_fst_withDensity_singleton_zero
    (w : ℝ × ℝ → ℝ≥0∞) (a : ℝ) :
    (((volume : Measure (ℝ × ℝ)).withDensity w).map Prod.fst) {a} = 0 := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a)]
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {a} =
      ({a} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext z
    simp
  rw [hpre]
  exact (withDensity_absolutelyContinuous (volume : Measure (ℝ × ℝ)) w)
    (volume_vertical_line_zero a)

end VPSP.N3ProfileTangentialAtomlessness20260927

#print axioms VPSP.N3ProfileTangentialAtomlessness20260927.map_fst_withDensity_singleton_zero
