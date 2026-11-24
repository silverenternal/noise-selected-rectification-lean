import Research.NoiseSelectedRectification.P2AffineSheetGeometry
import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership

/-!
# Euclidean NSR-S realization of the affine-sheet calibration

This focused calibration transports the literal affine residual `(s,v) ↦ v`
from product coordinates into the Euclidean ambient required by
`NSRSFibreSkeleton`.  It proves only the exact zero-fibre decomposition and
its one-branch local ownership.  It has no allocation, posterior, tail, or
Bernstein--von Mises conclusion.
-/

namespace VPSP.G2_2AffineSheetSkeleton20260923

open Set Filter Topology
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry

noncomputable section

abbrev Plane := NSRSAmbient 2
abbrev Line := NSRSAmbient 1

/-- The scalar affine-sheet residual in the Euclidean NSR-S codomain. -/
def affineSheetPlaneForward (x : Plane) : Line :=
  scalarToLine (affineSheetForward (planeToPair x))

def affineSheetPlaneTarget : Line := scalarToLine 0

def affineSheetPlaneStratum (_ : Unit) : Set Plane :=
  {x | (planeToPair x).2 = 0}

theorem affineSheetPlaneForward_eq_target_iff (x : Plane) :
    affineSheetPlaneForward x = affineSheetPlaneTarget ↔ (planeToPair x).2 = 0 := by
  unfold affineSheetPlaneForward affineSheetPlaneTarget
  rw [scalarToLine_injective.eq_iff]
  simp [affineSheetForward]

theorem measurable_affineSheetPlaneStratum (u : Unit) :
    MeasurableSet (affineSheetPlaneStratum u) := by
  change MeasurableSet ((fun x : Plane => (planeToPair x).2) ⁻¹' {0})
  exact isClosed_singleton.measurableSet.preimage
    ((continuous_snd.comp continuous_planeToPair).measurable)

/-- The affine sheet is a literal `NSRSFibreSkeleton 2 1 Unit`; the only
stratum is exactly the original zero fibre. -/
def affineSheetNSRSSkeleton : NSRSFibreSkeleton 2 1 Unit where
  forward := affineSheetPlaneForward
  target := affineSheetPlaneTarget
  stratum := affineSheetPlaneStratum
  stratum_measurable := measurable_affineSheetPlaneStratum
  strata_pairwise_disjoint := by
    intro a b hab
    exact False.elim (hab (Subsingleton.elim _ _))
  fibre_eq_iUnion := by
    ext x
    rw [Set.mem_setOf_eq, affineSheetPlaneForward_eq_target_iff]
    simp [affineSheetPlaneStratum]

/-- The unique affine branch owns the full exact fibre globally. -/
theorem affineSheetNSRSSkeleton_hasLocalStratumOwnership :
    HasLocalStratumOwnership affineSheetNSRSSkeleton := by
  intro alpha x hx
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  intro z hz
  change affineSheetPlaneForward z = affineSheetPlaneTarget ↔
    z ∈ affineSheetPlaneStratum alpha
  rw [affineSheetPlaneForward_eq_target_iff]
  rfl

/-- The skeleton's derived zero fibre is precisely the Euclidean horizontal
sheet, with no proxy fibre substituted. -/
theorem affineSheetNSRSSkeleton_zeroFibre :
    affineSheetNSRSSkeleton.zeroFibre = affineSheetPlaneStratum () := by
  rw [affineSheetNSRSSkeleton.zeroFibre_eq_iUnion]
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨u, hu⟩
    change x ∈ affineSheetPlaneStratum u at hu
    simpa only [Subsingleton.elim u ()] using hu
  · intro x hx
    exact Set.mem_iUnion.2 ⟨(), hx⟩

/-- The scalar-to-line coordinate transport is a literal continuous linear
map, kept explicit for the derivative/rank audit. -/
noncomputable def affineSheetScalarToLineLinear : ℝ →L[ℝ] Line :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)

theorem affineSheetScalarToLineLinear_apply (t : ℝ) :
    affineSheetScalarToLineLinear t = scalarToLine t := by
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  ext i
  fin_cases i
  simp [affineSheetScalarToLineLinear, scalarToLine]

noncomputable def affineSheetPlaneForwardLinear : Plane →L[ℝ] Line :=
  affineSheetScalarToLineLinear.comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp planeToPairLinear)

theorem affineSheetPlaneForwardLinear_apply (x : Plane) :
    affineSheetPlaneForwardLinear x = affineSheetPlaneForward x := by
  rw [affineSheetPlaneForwardLinear, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, planeToPairLinear_apply,
    affineSheetScalarToLineLinear_apply]
  rfl

theorem hasFDerivAt_affineSheetPlaneForward (x : Plane) :
    HasFDerivAt affineSheetPlaneForward affineSheetPlaneForwardLinear x := by
  have hfun : affineSheetPlaneForward = affineSheetPlaneForwardLinear := by
    funext z
    exact (affineSheetPlaneForwardLinear_apply z).symm
  rw [hfun]
  exact affineSheetPlaneForwardLinear.hasFDerivAt

theorem fderiv_affineSheetPlaneForward (x : Plane) :
    fderiv ℝ affineSheetPlaneForward x = affineSheetPlaneForwardLinear :=
  (hasFDerivAt_affineSheetPlaneForward x).fderiv

theorem scalarToLine_lineToScalar (y : Line) : scalarToLine (lineToScalar y) = y := by
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  ext i
  fin_cases i
  simp [scalarToLine, lineToScalar]

theorem affineSheetPlaneForwardLinear_range_eq_top :
    affineSheetPlaneForwardLinear.toLinearMap.range = ⊤ := by
  apply top_unique
  intro y hy
  refine ⟨pairToPlane (0, lineToScalar y), ?_⟩
  change affineSheetPlaneForwardLinear (pairToPlane (0, lineToScalar y)) = y
  rw [affineSheetPlaneForwardLinear_apply, affineSheetPlaneForward]
  rw [planeToPair_pairToPlane]
  exact scalarToLine_lineToScalar y

/-- The affine Euclidean residual is `C²` and full output rank everywhere,
so the public clean-stratum interface is instantiated from its literal
derivative rather than supplied as an axiom. -/
theorem affineSheetNSRSSkeleton_hasCleanStratumCompatibility :
    HasCleanStratumCompatibility affineSheetNSRSSkeleton := by
  apply hasCleanStratumCompatibility_of_fullOutputRank
  · change ContDiff ℝ 2 affineSheetPlaneForward
    have hfun : affineSheetPlaneForward = affineSheetPlaneForwardLinear := by
      funext z
      exact (affineSheetPlaneForwardLinear_apply z).symm
    rw [hfun]
    exact affineSheetPlaneForwardLinear.contDiff
  · intro alpha x hx
    change (fderiv ℝ affineSheetPlaneForward x).toLinearMap.range = ⊤
    rw [fderiv_affineSheetPlaneForward]
    exact affineSheetPlaneForwardLinear_range_eq_top

/-- The generic N0 theorem now yields a local recognition certificate for the
actual affine sheet in the Euclidean ambient. -/
theorem affineSheetNSRSSkeleton_exists_local_stratum_recognition
    (x : Plane) (hx : x ∈ affineSheetPlaneStratum ()) :
    ∃ u : Set Plane, u ∈ 𝓝 x ∧
      u ⊆ (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x).source ∧
      ∀ ⦃z : Plane⦄, z ∈ u →
        (z ∈ affineSheetPlaneStratum () ↔
          rankSelectedOrthogonalProductChart affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x z ∈
              ({derivativeRangeProjection (fderiv ℝ affineSheetPlaneForward x)
                (affineSheetPlaneForward x)} ×ˢ Set.univ)) := by
  exact exists_local_stratum_recognition affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    affineSheetNSRSSkeleton_hasLocalStratumOwnership () hx

end
end VPSP.G2_2AffineSheetSkeleton20260923

#print axioms VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward_eq_target_iff
#print axioms VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasLocalStratumOwnership
#print axioms VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_zeroFibre
#print axioms VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasCleanStratumCompatibility
#print axioms VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_exists_local_stratum_recognition
