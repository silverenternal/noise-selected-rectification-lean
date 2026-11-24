import Research.NoiseSelectedRectification.N1AffineActualPosteriorProductFactorization20260924
import Research.NoiseSelectedRectification.N1AffineSafeCoreGaussianCompactHead20260924
import Research.NoiseSelectedRectification.N1AffineUniformGlobalOwnedCOV20260924
import Research.NoiseSelectedRectification.P2NSRSDerivedPosteriorComplement

/-!
# Vanishing actual-posterior complement of the fixed affine candidate union

The candidate union in this file is `affineUniformCandidateUnion`; it is
chosen entirely from the affine geometry and has no prior or noise argument.
The proof combines a Gaussian-large compact zero-fibre head, one fixed
ambient thickening inside that union, exact tangent marginal factorization,
and concentration of the genuine residual posterior in the normal variable.
-/

namespace VPSP.N1AffineFixedCandidatePosteriorComplement20260924

open Filter MeasureTheory ProbabilityTheory Set Metric Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility.GaussianPriorCompatibility
open VPSP.P2NSRSDerivedPosteriorComplement
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N1AffineCanonicalBoundaryHausdorffNull20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineAEOwnedCoverAssembly20260924
open VPSP.N1AffineSafeCoreGaussianCompactHead20260924
open VPSP.N1AffineUniformCoreTubeCompactHead20260924
open VPSP.N1AffineUniformGlobalOwnedCOV20260924
open VPSP.N1AffineActualPosteriorProductFactorization20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem isOpen_affineUniformCandidateUnion
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    IsOpen (affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)) := by
  apply isOpen_iUnion
  intro i
  exact isOpen_affineUniformTripleCandidate
    (A := A) (hnonescape := hnonescape) (hne := hne)
    (decodeAffineUniformPair i)

/-- The fixed geometric candidate union has full transported tangent
Gaussian mass. -/
theorem affineTangentStandardGaussian_fixedCandidate_compl
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    affineTangentStandardGaussian
      (affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ = 0 := by
  let H1 : Measure Plane := Measure.euclideanHausdorffMeasure 1
  let Z : Set Plane := affineSheetNSRSSkeleton.zeroFibre
  let coreUnion : Set Plane :=
    ⋃ p, affineAnchoredCanonicalCoreCrossImage A hnonescape hne p
  let candidate : Set Plane := affineUniformCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne)
  have hZ : MeasurableSet Z := by
    rw [show Z = affineSheetNSRSSkeleton.stratum () by
      exact affineSheetNSRSSkeleton_zeroFibre]
    exact measurable_affineSheetPlaneStratum ()
  have hsafeH1 : ∀ᵐ x ∂H1, x ∈ Z → x ∈ coreUnion :=
    ae_mem_iUnion_affineAnchoredCanonicalCoreCrossImage_of_boundary_null
      A hnonescape hne H1
        (euclideanHausdorffMeasure_one_affineCanonicalBoundaryRemainder
          hnonescape hne)
  have hsafeRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ Z → x ∈ coreUnion :=
    Measure.absolutelyContinuous_restrict.ae_le hsafeH1
  have hZRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ Z := ae_restrict_mem hZ
  have hcoreRestrict : ∀ᵐ x ∂H1.restrict Z, x ∈ coreUnion := by
    filter_upwards [hsafeRestrict, hZRestrict] with x hs hz
    exact hs hz
  have hcoreGaussian : ∀ᵐ x ∂affineTangentStandardGaussian, x ∈ coreUnion :=
    affineTangentStandardGaussian_absolutelyContinuous_H1_restrict.ae_le
      hcoreRestrict
  have hcandidate : ∀ᵐ x ∂affineTangentStandardGaussian, x ∈ candidate := by
    filter_upwards [hcoreGaussian] with x hx
    exact iUnion_coreCrossImage_subset_affineUniformCandidateUnion hx
  apply ae_iff.mp
  simpa only [candidate, Set.mem_compl_iff, not_not, setOf_mem_eq] using hcandidate

/-- A Gaussian-large compact head can be chosen inside both the fixed
candidate union and the literal zero fibre. -/
theorem exists_compact_zeroFibreHead_fixedCandidate
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty}
    {eta : ℝ} (heta : 0 < eta) :
    ∃ head : Set Plane,
      IsCompact head ∧
      head ⊆ affineSheetNSRSSkeleton.zeroFibre ∧
      head ⊆ affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne) ∧
      affineTangentStandardGaussian headᶜ < ENNReal.ofReal eta := by
  let candidate : Set Plane := affineUniformCandidateUnion
    (A := A) (hnonescape := hnonescape) (hne := hne)
  let U : Set ℝ := affineSheetHorizontalParam ⁻¹' candidate
  have hUopen : IsOpen U :=
    (isOpen_affineUniformCandidateUnion
      (A := A) (hnonescape := hnonescape) (hne := hne)).preimage
      affineSheetHorizontalParam_isometry.continuous
  have hUfull : gaussianReal 0 1 Uᶜ = 0 := by
    have hmap := affineTangentStandardGaussian_fixedCandidate_compl
      (A := A) (hnonescape := hnonescape) (hne := hne)
    rw [affineTangentStandardGaussian, Measure.map_apply
      affineSheetHorizontalParam_isometry.continuous.measurable
      (isOpen_affineUniformCandidateUnion
        (A := A) (hnonescape := hnonescape) (hne := hne)).measurableSet.compl] at hmap
    simpa only [preimage_compl] using hmap
  obtain ⟨K, hKU, hKcompact, hdiff⟩ :=
    hUopen.measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top (gaussianReal 0 1) U)
      (show ENNReal.ofReal eta ≠ 0 by positivity)
  have hKcompl : gaussianReal 0 1 Kᶜ < ENNReal.ofReal eta := by
    have haeU : ∀ᵐ x ∂gaussianReal 0 1, x ∈ U := by
      apply ae_iff.mpr
      exact hUfull
    have heqMem : ∀ᵐ x ∂gaussianReal 0 1,
        (x ∈ U \ K ↔ x ∈ Kᶜ) := by
      filter_upwards [haeU] with x hx
      simp only [Set.mem_sdiff, Set.mem_compl_iff, hx, true_and]
    have heq : (U \ K : Set ℝ) =ᵐ[gaussianReal 0 1] (Kᶜ : Set ℝ) :=
      heqMem.mono fun _ hx => propext hx
    have hm : gaussianReal 0 1 (U \ K) = gaussianReal 0 1 Kᶜ :=
      measure_congr heq
    exact hm ▸ hdiff
  refine ⟨affineSheetHorizontalParam '' K,
    hKcompact.image affineSheetHorizontalParam_isometry.continuous, ?_, ?_, ?_⟩
  · rw [← range_affineSheetHorizontalParam_eq_zeroFibre]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hKU hx
  · rw [affineTangentStandardGaussian, Measure.map_apply
      affineSheetHorizontalParam_isometry.continuous.measurable
      (hKcompact.image affineSheetHorizontalParam_isometry.continuous).measurableSet.compl]
    have hpre : affineSheetHorizontalParam ⁻¹'
        (affineSheetHorizontalParam '' K)ᶜ = Kᶜ := by
      ext x
      simp [affineSheetHorizontalParam_isometry.injective.eq_iff]
    rw [hpre]
    exact hKcompl

/-- Distance from an ambient point to its horizontal projection is exactly
the norm of the literal residual. -/
theorem dist_affineHorizontalProjection_eq_residualNorm (z : Plane) :
    dist z (affineSheetHorizontalParam
      (affineSheetGlobalProductCoordinate z).2) =
      ‖affineSheetNSRSSkeleton.residual z‖ := by
  let p := planeToPair z
  rw [show z = pairToPlane p by exact (pairToPlane_planeToPair z).symm]
  simp only [affineSheetGlobalProductCoordinate, planeToPair_pairToPlane]
  rw [affineSheetHorizontalParam_eq_pairToPlane, dist_eq_norm]
  change ‖pairToPlane p - pairToPlane (p.1, 0)‖ = _
  rw [← pairToPlaneLinear_apply, ← pairToPlaneLinear_apply, ← map_sub,
    pairToPlaneLinear_apply]
  have hpSub : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  rw [hpSub, pairToPlaneLinear_apply]
  have hres : affineSheetNSRSSkeleton.residual (pairToPlane p) =
        scalarToLine p.2 := by
    simpa [affineSheetGlobalProductCoordinateInv] using
      (affineSheet_residual_globalInv p.2 p.1)
  rw [hres]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_pairToPlane 0 p.2]
  simp [scalarToLine, EuclideanSpace.norm_eq]
  exact (Real.sq_sqrt (sq_nonneg p.2)).symm

/-- The complement of a thickened zero-fibre head is contained in the union
of a literal residual tail and the pullback of the tangent-head complement. -/
theorem thickening_compl_subset_residualTail_union_tangentCompl
    {head : Set Plane} {delta : ℝ} :
    (thickening delta head)ᶜ ⊆
      {z | delta ≤ ‖affineSheetNSRSSkeleton.residual z‖} ∪
      {z | affineSheetHorizontalParam
        (affineSheetGlobalProductCoordinate z).2 ∈ headᶜ} := by
  intro z hz
  by_cases hn : delta ≤ ‖affineSheetNSRSSkeleton.residual z‖
  · exact Or.inl hn
  · right
    intro hbase
    apply hz
    rw [mem_thickening_iff]
    exact ⟨affineSheetHorizontalParam
      (affineSheetGlobalProductCoordinate z).2, hbase,
      (dist_affineHorizontalProjection_eq_residualNorm z).trans_lt
        (lt_of_not_ge hn)⟩

/-- Under the genuine posterior, the tangent pullback of a measurable
physical set has exactly its transported standard-Gaussian mass. -/
theorem actualPosterior_tangentPhysicalPullback
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {S : Set Plane} (hS : MeasurableSet S) :
    residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        {z | affineSheetHorizontalParam
          (affineSheetGlobalProductCoordinate z).2 ∈ S} =
      affineTangentStandardGaussian S := by
  let T : Set ℝ := affineSheetHorizontalParam ⁻¹' S
  have hT : MeasurableSet T := hS.preimage
    affineSheetHorizontalParam_isometry.continuous.measurable
  calc
    residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        {z | affineSheetHorizontalParam
          (affineSheetGlobalProductCoordinate z).2 ∈ S} =
      Measure.map (fun z : Plane =>
        (affineSheetGlobalProductCoordinate z).2)
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon) T := by
          have happ := (Measure.map_apply
            (μ := residualPosteriorMeasure affineSheetNSRSSkeleton
              affineSheetStandardGaussianPrior epsilon)
            (continuous_snd.comp
              continuous_affineSheetGlobalProductCoordinate).measurable hT).symm
          change (residualPosteriorMeasure affineSheetNSRSSkeleton
              affineSheetStandardGaussianPrior epsilon)
              ((Prod.snd ∘ affineSheetGlobalProductCoordinate) ⁻¹' T) =
            Measure.map (Prod.snd ∘ affineSheetGlobalProductCoordinate)
              (residualPosteriorMeasure affineSheetNSRSSkeleton
                affineSheetStandardGaussianPrior epsilon) T
          exact happ
    _ = gaussianReal 0 1 T := by
      have hm := map_tangent_actualResidualPosterior hepsilon
      exact congrArg (fun mu : Measure ℝ => mu T) hm
    _ = affineTangentStandardGaussian S := by
      rw [affineTangentStandardGaussian, Measure.map_apply
        affineSheetHorizontalParam_isometry.continuous.measurable hS]

/-- The actual residual posterior gives asymptotically full mass to the one
fixed, epsilon-independent affine candidate union. -/
theorem tendsto_actualResidualPosterior_fixedCandidate_compl_toReal_zero
    {A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    {hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty} :
    Tendsto (fun epsilon : ℝ =>
      (residualPosteriorMeasure affineSheetNSRSSkeleton
        affineSheetStandardGaussianPrior epsilon
        (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  letI : IsProbabilityMeasure affineSheetStandardGaussianPrior :=
    affineSheet_standardGaussianPrior_isProbability
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards with epsilon
    exact lt_of_lt_of_le hb ENNReal.toReal_nonneg
  · intro b hb
    obtain ⟨head, hcompact, hheadZ, hheadCandidate, hheadMass⟩ :=
      exists_compact_zeroFibreHead_fixedCandidate
        (A := A) (hnonescape := hnonescape) (hne := hne)
        (eta := b / 4) (by linarith)
    obtain ⟨delta, hdelta, htube⟩ :=
      hcompact.exists_thickening_subset_open
        (isOpen_affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))
        hheadCandidate
    have hnormal := tendsto_residualPosteriorMeasure_residual_ge_toReal_zero
      affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership hne
      affineSheetStandardGaussianPrior affineSheet_standardGaussianPriorCompatibility
      delta hdelta
    have hnormalEventually : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (residualPosteriorMeasure affineSheetNSRSSkeleton
          affineSheetStandardGaussianPrior epsilon
          {z | delta ≤ ‖affineSheetNSRSSkeleton.residual z‖}).toReal < b / 4 :=
      (tendsto_order.1 hnormal).2 (b / 4) (by linarith)
    filter_upwards [hnormalEventually, self_mem_nhdsWithin] with epsilon hn hepsilon
    let mu := residualPosteriorMeasure affineSheetNSRSSkeleton
      affineSheetStandardGaussianPrior epsilon
    let normalTail : Set Plane :=
      {z | delta ≤ ‖affineSheetNSRSSkeleton.residual z‖}
    let tangentTail : Set Plane := {z | affineSheetHorizontalParam
      (affineSheetGlobalProductCoordinate z).2 ∈ headᶜ}
    have hcandidateSubset :
        (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ ⊆
          normalTail ∪ tangentTail := by
      exact (compl_subset_compl.mpr htube).trans
        thickening_compl_subset_residualTail_union_tangentCompl
    have hle : mu (affineUniformCandidateUnion
          (A := A) (hnonescape := hnonescape) (hne := hne))ᶜ ≤
        mu normalTail + mu tangentTail :=
      (measure_mono hcandidateSubset).trans (measure_union_le _ _)
    have htangent : mu tangentTail = affineTangentStandardGaussian headᶜ := by
      exact actualPosterior_tangentPhysicalPullback hepsilon hcompact.measurableSet.compl
    letI : IsProbabilityMeasure mu :=
      residualPosteriorMeasure_isProbability affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        affineSheetStandardGaussianPrior hepsilon
    have hfinite : mu normalTail + mu tangentTail ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top mu normalTail,
        measure_ne_top mu tangentTail⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    rw [ENNReal.toReal_add (measure_ne_top mu normalTail)
      (measure_ne_top mu tangentTail), htangent] at hreal
    have htangentReal : (affineTangentStandardGaussian headᶜ).toReal < b / 4 := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hheadMass
      rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ b / 4)] at this
    exact lt_of_le_of_lt hreal (by linarith)

end
end VPSP.N1AffineFixedCandidatePosteriorComplement20260924

#print axioms VPSP.N1AffineFixedCandidatePosteriorComplement20260924.affineTangentStandardGaussian_fixedCandidate_compl
#print axioms VPSP.N1AffineFixedCandidatePosteriorComplement20260924.exists_compact_zeroFibreHead_fixedCandidate
#print axioms VPSP.N1AffineFixedCandidatePosteriorComplement20260924.thickening_compl_subset_residualTail_union_tangentCompl
#print axioms VPSP.N1AffineFixedCandidatePosteriorComplement20260924.actualPosterior_tangentPhysicalPullback
#print axioms VPSP.N1AffineFixedCandidatePosteriorComplement20260924.tendsto_actualResidualPosterior_fixedCandidate_compl_toReal_zero
