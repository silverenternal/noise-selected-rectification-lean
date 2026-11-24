import Research.NoiseSelectedRectification.P2ProfileSheetObservable

/-!
# Null-boundary reconciliation for the physical selected sheet

The selected-sheet DCT is most naturally stated on the closed strip obtained
as the image of the closed rescaling window.  The literal physical allocation
uses the strict strip so that it is disjoint from the root tubes.  This file
proves that the two differ only by the two horizontal Lebesgue-null lines.
It is therefore a geometric reconciliation, not an auxiliary allocation
convention.
-/

namespace VPSP.P2ProfileSheetBoundary

open Filter Topology MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry
open VPSP.P2ProfileSheetChangeOfVariables
open VPSP.P2ProfileGaussianDensity
open VPSP.P2ProfileSheetEvidence
open VPSP.P2ProfileSheetObservable

noncomputable section

/-- The closed selected sheet and the strict literal allocation agree almost
everywhere for ambient two-dimensional Lebesgue volume. -/
theorem closedProfileSheetTube_ae_eq_strictProfileSheetTube :
    closedProfileSheetTube =ᵐ[volume] strictProfileSheetTube := by
  let boundary : Set (ℝ × ℝ) :=
    {z | z.2 = (1 / 2 : ℝ) ∨ z.2 = -(1 / 2 : ℝ)}
  have hpos : (volume : Measure (ℝ × ℝ))
      (Set.univ ×ˢ ({(1 / 2 : ℝ)} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hneg : (volume : Measure (ℝ × ℝ))
      (Set.univ ×ˢ ({-(1 / 2 : ℝ)} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hboundary : (volume : Measure (ℝ × ℝ)) boundary = 0 := by
    rw [show boundary = (Set.univ ×ˢ ({(1 / 2 : ℝ)} : Set ℝ)) ∪
        (Set.univ ×ˢ ({-(1 / 2 : ℝ)} : Set ℝ)) by
      ext z
      simp [boundary]]
    exact measure_union_null hpos hneg
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z ∉ boundary := by
    rw [ae_iff]
    have hset : {z : ℝ × ℝ | ¬ z ∉ boundary} = boundary := by
      ext z
      simp only [mem_setOf_eq]
      by_cases h : z ∈ boundary <;> simp [h]
    rw [hset]
    exact hboundary
  filter_upwards [hae] with z hz
  change (z ∈ closedProfileSheetTube) = (z ∈ strictProfileSheetTube)
  apply propext
  unfold closedProfileSheetTube strictProfileSheetTube
  change (|z.2| ≤ (1 / 2 : ℝ)) ↔ |z.2| < (1 / 2 : ℝ)
  constructor
  · intro h
    rcases le_iff_eq_or_lt.mp h with hEq | hLt
    · have hcases : z.2 = (1 / 2 : ℝ) ∨ z.2 = -(1 / 2 : ℝ) := by
        rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hEq
        exact hEq
      exact False.elim (hz hcases)
    · exact hLt
  · exact fun h => le_of_lt h

/-- Any ambient set integral over the selected sheet is unchanged when the
closed DCT strip is replaced by the strict physical allocation. -/
theorem setIntegral_closedProfileSheetTube_eq_strictProfileSheetTube
    (f : ℝ × ℝ → ℝ) :
    ∫ z in closedProfileSheetTube, f z ∂volume =
      ∫ z in strictProfileSheetTube, f z ∂volume :=
  MeasureTheory.setIntegral_congr_set closedProfileSheetTube_ae_eq_strictProfileSheetTube

/-- The selected-sheet evidence limit is therefore valid on the strict,
pairwise-disjoint physical allocation rather than only on the closed DCT
proxy strip. -/
theorem inv_mul_strictProfileSheetTube_evidence_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z in strictProfileSheetTube, profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileSheetRescaledLimitDensity profile p ∂volume)) := by
  apply Tendsto.congr' ?_ (inv_mul_closedProfileSheetTube_evidence_tendsto profile)
  filter_upwards with epsilon
  rw [← setIntegral_closedProfileSheetTube_eq_strictProfileSheetTube]

/-- The same strict physical reconciliation holds for every bounded continuous
observable before posterior normalization. -/
theorem inv_mul_strictProfileSheetTube_ambientObservable_numerator_tendsto
    (profile : UniformlySeparatedSimpleRootProfile) (test : ℝ × ℝ → ℝ)
    (hcontinuous : Continuous test) (bound : ℝ) (hbound : ∀ p, ‖test p‖ ≤ bound) :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ *
      ∫ z in strictProfileSheetTube, test z * profileDensity profile epsilon z ∂volume)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : ℝ × ℝ, profileAmbientObservableLimitDensity profile test p ∂volume)) := by
  apply Tendsto.congr' ?_
    (inv_mul_closedProfileSheetTube_ambientObservable_numerator_tendsto
      profile test hcontinuous bound hbound)
  filter_upwards with epsilon
  rw [← setIntegral_closedProfileSheetTube_eq_strictProfileSheetTube]

end

end VPSP.P2ProfileSheetBoundary

#print axioms VPSP.P2ProfileSheetBoundary.closedProfileSheetTube_ae_eq_strictProfileSheetTube
#print axioms VPSP.P2ProfileSheetBoundary.setIntegral_closedProfileSheetTube_eq_strictProfileSheetTube
#print axioms VPSP.P2ProfileSheetBoundary.inv_mul_strictProfileSheetTube_evidence_tendsto
#print axioms VPSP.P2ProfileSheetBoundary.inv_mul_strictProfileSheetTube_ambientObservable_numerator_tendsto
