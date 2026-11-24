import Research.NoiseSelectedRectification.P2NSRSPeriodicExplicitNonescape
import Research.NoiseSelectedRectification.P2NSRSPeriodicGenericPosteriorBridge

/-! A transported explicit periodic physical allocation on the NSR-S Plane.
Its cells are the P1 sheet tube and isolated-root boxes, not the canonical
least reciprocal-grid COV cells. -/

namespace VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927

open Set MeasureTheory Topology
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P1StratifiedActualPosteriorLaw
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicExplicitNonescape
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2NSRSCanonicalComplementSuppression
open Filter

noncomputable section

/-- The literal sheet/isolated physical cell transported to Euclidean Plane. -/
def periodicExplicitPlaneCell (epsilon : ℝ) (i : ℕ) : Set Plane :=
  planeToPair ⁻¹' periodicTubeCell epsilon i

theorem measurableSet_periodicExplicitPlaneCell (epsilon : ℝ) (i : ℕ) :
    MeasurableSet (periodicExplicitPlaneCell epsilon i) :=
  (measurableSet_periodicTubeCell epsilon i).preimage continuous_planeToPair.measurable

theorem periodicExplicitPlaneCell_pairwise_disjoint (epsilon : ℝ) :
    Pairwise (Function.onFun Disjoint (periodicExplicitPlaneCell epsilon)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  exact Set.disjoint_left.mp (periodicTubeCell_pairwise_disjoint epsilon hij) hxi hxj

/-- The complement of the transported physical cell union. -/
def periodicExplicitPlaneCemetery (epsilon : ℝ) : Set Plane :=
  (⋃ i : ℕ, periodicExplicitPlaneCell epsilon i)ᶜ

/-- A genuine measurable, disjoint Plane allocation, separate from the
canonical strict-IFT selector. -/
def periodicExplicitPlaneAllocation : PhysicalTubeAllocation Plane where
  cell := periodicExplicitPlaneCell
  cell_measurable := measurableSet_periodicExplicitPlaneCell
  cell_pairwise_disjoint := periodicExplicitPlaneCell_pairwise_disjoint
  cemetery := periodicExplicitPlaneCemetery
  cemetery_eq_compl_iUnion := by intro epsilon; rfl

/-- The explicit Plane allocation has exactly the existing explicit F-side
physical region as its cell union. -/
theorem periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion :
    (⋃ i : ℕ, periodicExplicitPlaneCell 0 i) =
      periodicNSRSExplicitPhysicalRegion := by
  ext x
  simp only [periodicExplicitPlaneCell, periodicNSRSExplicitPhysicalRegion,
    mem_iUnion, mem_preimage, mem_setOf_eq]

/-- Its actual cemetery is the previously certified explicit complement. -/
theorem periodicExplicitPlaneCemetery_eq_explicitPhysicalRegion_compl :
    periodicExplicitPlaneCemetery 0 = periodicNSRSExplicitPhysicalRegionᶜ := by
  rw [periodicExplicitPlaneCemetery, periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion]

/-- Uniform low-residual nonescape for the explicit physical atlas, with one
fixed norm threshold independent of the sheet tangent or isolated-root index. -/
theorem periodicExplicitPlaneAllocation_uniform_nonescape
    (x : Plane) (hx : ‖periodicNSRSSkeleton.residual x‖ < 1 / 4) :
    x ∈ ⋃ i : ℕ, periodicExplicitPlaneCell 0 i := by
  rw [periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion]
  apply periodicNSRS_residual_sq_lowEnergy_mem_explicitPhysicalRegion
  nlinarith [norm_nonneg (periodicNSRSSkeleton.residual x)]

/-- The prior-weighted likelihood on the same explicit Plane cemetery is
super-polynomially suppressed. This connects the new allocation to the
existing concrete NSR-S numerator estimate without changing its cells. -/
theorem periodicExplicitPlaneCemetery_rescaled_likelihood_tendsto_zero
    (mu : Measure Plane) [IsProbabilityMeasure mu] (q : ℕ) :
    Tendsto
      (fun epsilon : ℝ =>
        (∫ x in periodicExplicitPlaneCemetery 0,
          residualGaussianLikelihood periodicNSRSSkeleton epsilon x ∂mu) /
          epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [periodicExplicitPlaneCemetery_eq_explicitPhysicalRegion_compl]
  exact rescaled_setIntegral_periodicNSRS_explicitComplement_tendsto_zero mu q

end
end VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927

#print axioms VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927.measurableSet_periodicExplicitPlaneCell
#print axioms VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927.periodicExplicitPlaneCell_pairwise_disjoint
#print axioms VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927.periodicExplicitPlaneCell_union_eq_explicitPhysicalRegion
#print axioms VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927.periodicExplicitPlaneAllocation_uniform_nonescape
#print axioms VPSP.N2PeriodicExplicitPlaneAtlasBridge20260927.periodicExplicitPlaneCemetery_rescaled_likelihood_tendsto_zero
