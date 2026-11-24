import Research.NoiseSelectedRectification.N2ProfileClassIsolatedSeries20260927
import Research.NoiseSelectedRectification.N2ProfileClassFullEvidenceConsumer20260927

/-! Exact bridge from the isolated producer to the full-evidence consumer. -/

namespace VPSP.N2ProfileClassFullEvidenceFromGeometry20260927

open Filter Topology MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

/-- Both the isolated producer and the full-evidence consumer use the same
literal physical boxes, merely indexed as a product or an iterated union. -/
theorem rootBoxFamily_union_eq_classRootUnion
    (profile : PeriodicSimpleRootProfile) (ρ : ℝ) :
    (⋃ i : RootLabel profile, rootBoxFamily profile ρ i) =
      ⋃ r : profile.roots, ⋃ n : ℤ, profileClassRootBox profile ρ r n := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨r, n⟩, hz⟩
    exact ⟨r, n, by simpa [rootBoxFamily, physicalRootBox, profileClassRootBox] using hz⟩
  · rintro ⟨r, n, hz⟩
    exact ⟨(r, n), by simpa [rootBoxFamily, physicalRootBox, profileClassRootBox] using hz⟩

/-- The producer includes the standard Gaussian normalizing constant inside
its density, while the consumer places it outside the set integral. -/
theorem normalized_density_eq_classDensity
    (profile : PeriodicSimpleRootProfile) (ε : ℝ) (z : ℝ × ℝ) :
    VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity profile ε z =
      standardGaussianNormalizingConstant 2 * profileClassDensity profile ε z := by
  unfold VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity
    profileClassDensity VPSP.P2ProfileGaussianDensity.gaussianPrior
  ring

theorem profileClassPhysicalRootUnionMass_eq_producer
    (profile : PeriodicSimpleRootProfile) (ρ ε : ℝ) :
    profileClassPhysicalRootUnionMass profile ρ ε =
      ∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
        VPSP.N2ProfileClassIsolatedPhysicalCOV20260927.profilePhysicalDensity
          profile ε z ∂volume := by
  rw [rootBoxFamily_union_eq_classRootUnion]
  unfold profileClassPhysicalRootUnionMass
  rw [← integral_const_mul]
  apply setIntegral_congr_fun
    (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      measurableSet_profileClassRootBox profile ρ r n)
  intro z _
  exact (normalized_density_eq_classDensity profile ε z).symm

/-- The isolated producer directly supplies the consumer's one remaining
root-union limit, with a common radius and unchanged physical coefficient. -/
theorem exists_profileClassPhysicalRootUnionMass_secondOrder_limit
    (profile : PeriodicSimpleRootProfile) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧
      Tendsto (fun ε : ℝ =>
        profileClassPhysicalRootUnionMass profile ρ ε / ε ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑' i : RootLabel profile, isolatedCellCoefficient profile i)) := by
  obtain ⟨ρ, hρ, hρquarter, hroot⟩ :=
    exists_physicalRootUnion_secondOrder_limit profile
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  simpa only [profileClassPhysicalRootUnionMass_eq_producer] using hroot

#print axioms VPSP.N2ProfileClassFullEvidenceFromGeometry20260927.exists_profileClassPhysicalRootUnionMass_secondOrder_limit

end
end VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
