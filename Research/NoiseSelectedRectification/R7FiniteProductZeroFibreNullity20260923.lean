import Research.NoiseSelectedRectification.R7FiniteJointWeightedTaggedSquareTransport20260923

/-!
# Null zero fibre for finite tagged-square branch reassembly

The square/sign map has a third, zero-sign fibre.  This module isolates the
measure-theoretic fact needed to remove that fibre when the first coordinate
has Lebesgue reference: it remains null after pairing with any auxiliary
measure and after an arbitrary `withDensity` tilt.  The result is intentionally
only a nullity/removal atom; it supplies neither a branch COV nor a coordinate
law.
-/

namespace VPSP.R7FiniteProductZeroFibreNullity20260923

open MeasureTheory Set
noncomputable section

/-- The exceptional `x = 0` fibre in a product whose first coordinate is real. -/
def zeroXFibre {Y : Type*} : Set (ℝ × Y) := {z | z.1 = 0}

lemma measurableSet_zeroXFibre {Y : Type*} [MeasurableSpace Y] :
    MeasurableSet (@zeroXFibre Y) := by
  exact MeasurableSet.preimage (measurableSet_singleton 0) measurable_fst

/-- Pairing Lebesgue measure in the square-root coordinate with any auxiliary
measure leaves its zero fibre null.  No finiteness assumption on `ν` is needed
for this nullity statement. -/
theorem volume_prod_zeroXFibre {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) :
    (volume.prod ν) zeroXFibre = 0 := by
  apply Measure.measure_prod_null_of_ae_null measurableSet_zeroXFibre
  apply (ae_iff.mpr ?_)
  change volume {x : ℝ | ¬ ν ((Prod.mk x : Y → ℝ × Y) ⁻¹' (@zeroXFibre Y)) = 0} = 0
  exact measure_mono_null
    (show {x : ℝ | ¬ ν ((Prod.mk x : Y → ℝ × Y) ⁻¹' (@zeroXFibre Y)) = 0} ⊆ {0} by
      intro x hx
      simp only [mem_setOf_eq, mem_singleton_iff] at hx ⊢
      by_contra hne
      have hempty : (Prod.mk x : Y → ℝ × Y) ⁻¹' (@zeroXFibre Y) = ∅ := by
        ext y
        simp [zeroXFibre, hne]
      simp [hempty] at hx) Real.volume_singleton

/-- A density tilt of the finite-product reference still charges no mass to
`x = 0`. -/
theorem withDensity_volume_prod_zeroXFibre {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (w : ℝ × Y → ENNReal) :
    ((volume.prod ν).withDensity w) zeroXFibre = 0 := by
  exact (withDensity_absolutelyContinuous (volume.prod ν) w)
    (volume_prod_zeroXFibre ν)

/-- The exceptional branch can be deleted before applying any measurable
coordinate map. -/
theorem restrict_withDensity_volume_prod_zeroXFibre_eq_zero
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (w : ℝ × Y → ENNReal) :
    ((volume.prod ν).withDensity w).restrict zeroXFibre = 0 := by
  apply Measure.restrict_zero_set
  exact withDensity_volume_prod_zeroXFibre ν w

/-- Consequently the tagged-square image of the isolated zero branch is the
zero measure, for any measurable output map. -/
theorem map_restrict_withDensity_volume_prod_zeroXFibre_eq_zero
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Y) (w : ℝ × Y → ENNReal) (f : ℝ × Y → Z) :
    Measure.map f (((volume.prod ν).withDensity w).restrict zeroXFibre) = 0 := by
  rw [restrict_withDensity_volume_prod_zeroXFibre_eq_zero ν w, Measure.map_zero]

/-- In particular, the branch-aware tagged-square coordinate receives no mass
from its zero-sign fibre. -/
theorem map_squareSignJointMap_restrict_withDensity_volume_prod_zeroXFibre_eq_zero
    (ν : Measure ℝ) (w : ℝ × ℝ → ENNReal) :
    Measure.map
        VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923.squareSignJointMap
        (((volume.prod ν).withDensity w).restrict zeroXFibre) = 0 := by
  exact map_restrict_withDensity_volume_prod_zeroXFibre_eq_zero ν w _

end
end VPSP.R7FiniteProductZeroFibreNullity20260923

#print axioms VPSP.R7FiniteProductZeroFibreNullity20260923.volume_prod_zeroXFibre
#print axioms VPSP.R7FiniteProductZeroFibreNullity20260923.withDensity_volume_prod_zeroXFibre
#print axioms VPSP.R7FiniteProductZeroFibreNullity20260923.map_restrict_withDensity_volume_prod_zeroXFibre_eq_zero
#print axioms VPSP.R7FiniteProductZeroFibreNullity20260923.map_squareSignJointMap_restrict_withDensity_volume_prod_zeroXFibre_eq_zero
