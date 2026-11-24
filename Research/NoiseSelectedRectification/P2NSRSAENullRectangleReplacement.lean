import Research.NoiseSelectedRectification.P2NSRSFiniteSourceHeadRefinement

/-!
# A.e.-null rectangle replacement for a finite NSR-S source head

A finite family of local rectangles may replace a finite ambient source head
in a finite-noise integral exactly when its omitted part is null for the
measure used in that integral.  This module records that condition as an
explicit interface.  It does not derive nullity from zero-fibre coverage,
compactness, or local chart geometry.
-/

namespace VPSP.P2NSRSAENullRectangleReplacement

open Filter MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSFiniteSourceHeadRefinement
open VPSP.P2NSRSCanonicalPhysicalRegion

noncomputable section

/-- A candidate rectangle union contains a set `μ`-a.e. precisely when the
omitted part is `μ`-null. -/
theorem ae_mem_iff_measure_diff_eq_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (H R : Set X) :
    (∀ᵐ x ∂μ, x ∈ H → x ∈ R) ↔ μ (H \ R) = 0 :=
  ae_le_set

/-- The a.e.-null omitted-complement condition is sufficient for exact
finite-noise set-integral replacement for every vector-valued integrand. -/
theorem setIntegral_eq_setIntegral_inter_of_measure_diff_eq_zero
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (H R : Set X) (f : X → E)
    (hnull : μ (H \ R) = 0) :
    (∫ x in H, f x ∂μ) = ∫ x in H ∩ R, f x ∂μ := by
  exact MeasureTheory.setIntegral_congr_set
    (show (fun x => x ∈ H) =ᵐ[μ] (fun x => x ∈ H ∩ R) by
      filter_upwards [(ae_mem_iff_measure_diff_eq_zero μ H R).2 hnull] with x hx
      apply propext
      constructor
      · intro hxH
        exact ⟨hxH, hx hxH⟩
      · intro hxHR
        exact hxHR.1)

/-- The exact finite-source-head specialization: a finite family of Borel
rectangles may replace the ambient source head in every finite-noise integral
once, and only once, its omitted ambient part is null for that noise measure.
The premise is intentionally not derived here. -/
theorem sourceHead_setIntegral_eq_rectangleUnion_of_measure_diff_eq_zero
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (head : Finset (CanonicalSourceIndex data))
    (rectangle : ℕ → Set (NSRSAmbient d)) (N : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (NSRSAmbient d)) (f : NSRSAmbient d → E)
    (hnull : μ (nearLevelAllocatedSourceHead data hclean howner hnonescape hne head \
      ⋃ n ∈ Finset.range N, rectangle n) = 0) :
    (∫ x in nearLevelAllocatedSourceHead data hclean howner hnonescape hne head, f x ∂μ) =
      ∫ x in nearLevelAllocatedSourceHead data hclean howner hnonescape hne head ∩
        ⋃ n ∈ Finset.range N, rectangle n, f x ∂μ := by
  exact setIntegral_eq_setIntegral_inter_of_measure_diff_eq_zero μ _ _ f hnull

end

end VPSP.P2NSRSAENullRectangleReplacement

#print axioms VPSP.P2NSRSAENullRectangleReplacement.ae_mem_iff_measure_diff_eq_zero
#print axioms VPSP.P2NSRSAENullRectangleReplacement.setIntegral_eq_setIntegral_inter_of_measure_diff_eq_zero
#print axioms VPSP.P2NSRSAENullRectangleReplacement.sourceHead_setIntegral_eq_rectangleUnion_of_measure_diff_eq_zero
