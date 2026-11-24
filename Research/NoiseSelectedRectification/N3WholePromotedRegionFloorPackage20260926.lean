import Research.NoiseSelectedRectification.P2N3PromotedRegionGapBridge20260926
import Research.NoiseSelectedRectification.P2NSRSPromotedComplementTail

/-!
# N3 whole-promoted-region geometry and evidence-floor package

This package closes one concrete caller boundary at the level of the whole
promoted region.  It combines the exact self-image/global-gap bridge with the
existing positive local-cell limit adapter.  It deliberately does not identify
an individual cell with the promoted region.
-/

namespace VPSP.N3WholePromotedRegionFloorPackage20260926

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P1EnergyGapPosteriorTail

noncomputable section

/-- The whole promoted allocation has a literal self-image and its complement
is contained in the certified Gaussian-gap cemetery.  If one allocated cell
has a positive rescaled likelihood limit, the same package also exports the
eventual full-evidence floor needed for normalized tail transfer. -/
theorem wholePromotedRegion_geometry_and_floor
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    (n q : ℕ) (L : ℝ) (hL : 0 < L)
    (hlimit : Tendsto (fun epsilon : ℝ =>
      (∫ x in nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n,
        residualGaussianLikelihood data epsilon x ∂mu) / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    let A := nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne
    let promotedComplement :=
      (residualNearLevelSet data (Classical.choose hnonescape))ᶜ
    A = A ∧
      (Set.univ : Set (NSRSAmbient d)) \ A ⊆ promotedComplement ∧
      (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (L / 2) * epsilon ^ q ≤
          energyGapEvidence mu (residualEnergy data) epsilon) := by
  dsimp
  refine ⟨rfl, ?_, ?_⟩
  · exact VPSP.P2N3PromotedRegionGapBridge20260926.compl_nearLevelCanonicalAllocatedRegion_subset_compl_residualNearLevelSet
      data hclean howner hnonescape hne
  · exact eventually_residualEvidence_ge_selectedCell_floor_of_rescaled_limit
      data hclean howner hnonescape hne mu n q L hL hlimit

end
end VPSP.N3WholePromotedRegionFloorPackage20260926

#print axioms VPSP.N3WholePromotedRegionFloorPackage20260926.wholePromotedRegion_geometry_and_floor
