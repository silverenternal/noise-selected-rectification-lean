import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionGaussianTail
import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedLocalRefinement
import Research.NoiseSelectedRectification.P2NSRSFiniteOwnedEuclideanInverseWindows
import Research.NoiseSelectedRectification.P2NSRSPeriodicCleanCompatibility

/-!
# Explicit physical owner and charge tail for the periodic isolated witness

This is a deliberately model-specific positive atom.  The periodic isolated
branches have a literal single owner: their disjoint physical boxes are exact
images of one common open product rectangle under the explicit translation
coordinates.  The same coordinate has unit Jacobian, and the resulting
branch charge is summable under the actual Gaussian prior.

It does not identify this explicit translation coordinate with the general
rank-selected local inverse, nor identify its Gaussian coefficient with the
live closed-grid `G_q` charge.  Those are the open general-NSR-S bridges.
-/

namespace VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail

open Set MeasureTheory Metric
open scoped BigOperators
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1PeriodicMixedCodimensionGaussianTail
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicIsolatedLocalRefinement
open VPSP.P2NSRSFiniteOwnedEuclideanInverseWindows
open VPSP.P2NSRSPeriodicCleanCompatibility

noncomputable section

/-- The common open normal-coordinate rectangle for every explicit isolated
physical box.  Since the isolated roots have full rank, this has no tangent
factor; it is a genuine two-normal product rectangle in the displayed model. -/
def periodicIsolatedOpenCoordinateBox : Set (ℝ × ℝ) :=
  Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)

/-- Each physical isolated box is exactly the image of the common product
rectangle under its own owner translation. -/
theorem periodicIsolatedTube_eq_openCoordinateImage (n : ℤ) :
    periodicIsolatedTube n =
      periodicIsolatedTubeCoordinate n '' periodicIsolatedOpenCoordinateBox := by
  ext z
  constructor
  · intro hz
    refine ⟨(z.1 - (n : ℝ), z.2 - 1), ?_, ?_⟩
    · constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · ext <;> simp [periodicIsolatedTubeCoordinate]
  · rintro ⟨w, hw, rfl⟩
    constructor
    · change (n : ℝ) - 1 / 4 < (n : ℝ) + w.1 ∧
        (n : ℝ) + w.1 < (n : ℝ) + 1 / 4
      constructor <;> linarith [hw.1.1, hw.1.2]
    · change (1 / 2 : ℝ) < 1 + w.2 ∧ 1 + w.2 < 3 / 2
      constructor <;> linarith [hw.2.1, hw.2.2]

/-- The literal integer enumeration is therefore a measurable, single-charge
physical owner family for the explicit isolated branches. -/
theorem periodic_explicitOwner_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint (fun i : ℕ =>
      periodicIsolatedTube (periodicIsolatedIndex i))) :=
  periodicIsolatedTube_pairwise_disjoint

/-- The physical per-owner charge is bounded by a summable branch-position
coefficient at the exact codimension-two scale. -/
theorem periodic_explicitOwner_physicalCharge_le {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    ∫ x in periodicIsolatedTube (periodicIsolatedIndex i),
      periodicPosteriorDensity epsilon x ∂volume ≤
      (Real.exp (1 / 32 : ℝ) * periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) :=
  periodicPosteriorDensity_isolatedTube_mass_le hepsilon i

/-- The explicit owner charges are summable; hence their literal disjoint
union has the checked physical `O(epsilon^2)` bound. -/
theorem periodic_explicitOwner_summableCharge_and_unionTail {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    Summable periodicIsolatedGaussianBudget ∧
    (∫ x in (⋃ i : ℕ, periodicIsolatedTube (periodicIsolatedIndex i)),
      periodicPosteriorDensity epsilon x ∂volume) ≤
      (Real.exp (1 / 32 : ℝ) * ∑' i : ℕ, periodicIsolatedGaussianBudget i) *
        (4 * Real.pi * epsilon ^ 2) := by
  exact ⟨summable_periodicIsolatedGaussianBudget,
    periodicPosteriorDensity_iUnion_isolatedTubes_mass_le hepsilon⟩

/-- The F-derived local inverse is compatible with every explicit owner box
at its root, while the previous statements provide the separate physical
product-owner and charge facts.  The radius remains pointwise. -/
theorem periodic_explicitOwner_has_Flocal_seed (n : ℤ) :
    let x : Plane := pairToPlane (periodicIsolatedPoint n)
    let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
      contDiff_periodicPlaneForward.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse
      periodicNSRSSkeleton.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate
      periodicNSRSSkeleton.forward hf x x
    ∃ r : ℝ, 0 < r ∧ Xi '' closedBall p0 r ⊆
      planeToPair ⁻¹' periodicIsolatedTube n :=
  exists_isolatedLocalInverse_closedBall_subset_explicitTube n

/-- Every specified nonempty finite head of periodic isolated roots has one
positive scalar radius valid in its actual F-derived inverse coordinates.
This is a derived finite-head statement, not an assumed common window. -/
theorem exists_periodic_isolatedFiniteHead_common_Flocal_radius
    (head : Finset ℤ) (hhead : head.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ n ∈ head,
      let hf : ContDiff ℝ 1 periodicNSRSSkeleton.forward :=
        contDiff_periodicPlaneForward.of_le (by norm_num)
      let q0 := euclideanRankSelectedProductCoordinate periodicNSRSSkeleton.forward hf
        (pairToPlane (periodicIsolatedPoint n)) (pairToPlane (periodicIsolatedPoint n))
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf
        (pairToPlane (periodicIsolatedPoint n))).target ∧
      ∀ q ∈ U,
        euclideanRankSelectedProductCoordinateLocalInverse periodicNSRSSkeleton.forward hf
          (pairToPlane (periodicIsolatedPoint n)) q =
          (euclideanRankSelectedProductChart periodicNSRSSkeleton.forward hf
            (pairToPlane (periodicIsolatedPoint n))).symm q ∧
        ((euclideanRankSelectedProductCoordinateLocalInverse periodicNSRSSkeleton.forward hf
          (pairToPlane (periodicIsolatedPoint n)) q) ∈
            periodicNSRSSkeleton.stratum (Sum.inr n) ↔
          q.fst = derivativeRangeProjection
            (fderiv ℝ periodicNSRSSkeleton.forward (pairToPlane (periodicIsolatedPoint n)))
              (periodicNSRSSkeleton.forward (pairToPlane (periodicIsolatedPoint n)))) := by
  exact exists_common_pos_radius_owned_euclideanLocalInverseBalls
    periodicNSRSSkeleton periodicNSRSSkeleton_hasCleanStratumCompatibility
    periodicNSRSSkeleton_hasLocalStratumOwnership
    (fun n : ℤ => pairToPlane (periodicIsolatedPoint n)) (fun n : ℤ => Sum.inr n)
    (by intro n; rfl) head hhead

end
end VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail

#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.periodicIsolatedTube_eq_openCoordinateImage
#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.periodic_explicitOwner_pairwise_disjoint
#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.periodic_explicitOwner_physicalCharge_le
#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.periodic_explicitOwner_summableCharge_and_unionTail
#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.periodic_explicitOwner_has_Flocal_seed
#print axioms VPSP.P2NSRSPeriodicIsolatedExplicitOwnerTail.exists_periodic_isolatedFiniteHead_common_Flocal_radius
