import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionSelection

/-!
# Explicit product owner and posterior mass for the periodic sheet

The periodic positive witness has a literal codimension-one physical owner.
This module records only that model-specific fact: the full sheet tube is an
identity-coordinate product, each of its points has allocated owner zero, and
its actual normalized posterior mass tends to one.  It does not identify the
physical owner with a general NSR-S inverse chart or prove a general owner
construction.
-/

namespace VPSP.P2NSRSPeriodicSheetExplicitOwnerMass

open Filter MeasureTheory Set Topology
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1PeriodicMixedCodimensionSelection

noncomputable section

/-- The sheet owner's literal product-coordinate domain. -/
def periodicSheetOwnerDomain : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The sheet owner uses the ambient product coordinate itself. -/
def periodicSheetOwnerCoordinate : ℝ × ℝ → ℝ × ℝ := id

/-- The full physical sheet tube is the exact image of one product domain. -/
theorem periodicSheetTube_eq_ownerCoordinate_image :
    periodicSheetTube = periodicSheetOwnerCoordinate '' periodicSheetOwnerDomain := by
  ext z
  simp [periodicSheetTube, periodicSheetOwnerDomain, periodicSheetOwnerCoordinate]

/-- A point in the physical sheet tube has exactly the sheet's allocated
owner.  The conclusion concerns ambient ownership, so it remains valid even
though the tangent coordinate ranges over the whole real line. -/
theorem existsUnique_periodicAllocatedOwner_of_mem_sheetTube {z : ℝ × ℝ}
    (hz : z ∈ periodicSheetTube) :
    ∃! i : ℕ, z ∈ periodicTubeCell 0 i := by
  refine ⟨0, ?_, ?_⟩
  · simpa [periodicTubeCell] using hz
  · intro j hj
    by_contra hj0
    have hdisjoint : Disjoint (periodicTubeCell 0 0) (periodicTubeCell 0 j) :=
      periodicTubeCell_pairwise_disjoint 0 (fun h => hj0 h.symm)
    exact Set.disjoint_left.mp hdisjoint (by simpa [periodicTubeCell] using hz) hj

/-- The true normalized posterior selects the single explicit sheet owner.
This is an ambient physical-owner conclusion for the periodic witness, not a
general NSR-S selection theorem. -/
theorem periodicSheetOwner_posteriorMass_tendsto_one :
    Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetTube, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcompl : Tendsto (fun epsilon : ℝ =>
      ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : periodicSheetNormalTube (1 / 2 : ℝ) = periodicSheetTube := by
      ext z
      simp [periodicSheetNormalTube, periodicSheetTube]
    rw [← heq]
    exact periodicPosteriorWeight_sheetNormalTube_compl_mass_tendsto_zero
      (delta := (1 / 2 : ℝ)) (by norm_num)
  have hidentity : ∀ epsilon : ℝ,
      (∫ x in periodicSheetTube, periodicPosteriorWeight epsilon x ∂volume) =
        1 - ∫ x in periodicSheetTubeᶜ, periodicPosteriorWeight epsilon x ∂volume := by
    intro epsilon
    have hsum := integral_add_compl measurableSet_periodicSheetTube
      (integrable_periodicPosteriorWeight epsilon)
    have htotal := integral_periodicPosteriorWeight_eq_one epsilon
    linarith
  have hlimit : Tendsto (fun epsilon : ℝ =>
      (1 : ℝ) - ∫ x in periodicSheetTubeᶜ,
        periodicPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 1)).sub hcompl
  have heventual : (fun epsilon : ℝ =>
      ∫ x in periodicSheetTube, periodicPosteriorWeight epsilon x ∂volume) =ᶠ[𝓝[>] (0 : ℝ)]
      fun epsilon => 1 - ∫ x in periodicSheetTubeᶜ,
        periodicPosteriorWeight epsilon x ∂volume :=
    Filter.Eventually.of_forall hidentity
  simpa using hlimit.congr' heventual.symm

end
end VPSP.P2NSRSPeriodicSheetExplicitOwnerMass

#print axioms VPSP.P2NSRSPeriodicSheetExplicitOwnerMass.periodicSheetTube_eq_ownerCoordinate_image
#print axioms VPSP.P2NSRSPeriodicSheetExplicitOwnerMass.existsUnique_periodicAllocatedOwner_of_mem_sheetTube
#print axioms VPSP.P2NSRSPeriodicSheetExplicitOwnerMass.periodicSheetOwner_posteriorMass_tendsto_one
