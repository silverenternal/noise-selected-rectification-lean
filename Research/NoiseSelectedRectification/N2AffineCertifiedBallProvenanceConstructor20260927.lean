import Research.NoiseSelectedRectification.N2AffineBallDisjointificationTrace20260927

/-! Replay of the existing certified-radius constructor while retaining the
literal parent-ball sequence that its original result type erases. -/

namespace VPSP.N2AffineCertifiedBallProvenanceConstructor20260927

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P1CleanStratumLocalRecognition VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow VPSP.P2NSRSLocalChart
open VPSP.P2NSRSCountableOwnershipCover VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSCanonicalGridCOV VPSP.P2NSRSLocalCOVCell
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G1_2JointRefinementPreimageMeasurability20260924
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.N1AffineHorizontalGaussianTransport20260924
open VPSP.N2AffineBallDisjointificationTrace20260927
open VPSP.N2AffineCertifiedCellActualLimit20260927
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetGaussianPrior20260923

noncomputable section

set_option maxHeartbeats 800000

abbrev Plane := NSRSAmbient 2

structure AffineCertifiedBallProvenance where
  allocation : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  center : ℕ → Plane
  parentRadius : ℕ → ℝ
  ambient_eq_disjointifiedBall : ∀ i,
    allocation.anchored.ambientCell i =
      disjointifyCover (ballParent center parentRadius) i

/-- The original certified-radius construction, with the exact ball centres
and minimum radii retained as data for the boundary-trace proof. -/
theorem exists_affineCertifiedBallProvenance : Nonempty AffineCertifiedBallProvenance := by
  classical
  let data := affineSheetNSRSSkeleton
  let hclean := affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  let howner := affineSheetNSRSSkeleton_hasLocalStratumOwnership
  have hne : data.zeroFibre.Nonempty := by
    rw [affineSheetNSRSSkeleton_zeroFibre]
    exact ⟨affineSheetHorizontalParam 0, by
      rw [affineSheetHorizontalParam_eq_pairToPlane]
      change (planeToPair (pairToPlane (0, 0))).2 = 0
      rw [planeToPair_pairToPlane]⟩
  have hstratum : ∀ z : data.zeroFibre, ∃ alpha : Unit,
      (z : Plane) ∈ data.stratum alpha := by
    intro z
    have hz : (z : Plane) ∈ ⋃ alpha, data.stratum alpha := by
      rw [← data.zeroFibre_eq_iUnion]
      exact z.property
    exact mem_iUnion.mp hz
  choose alpha halpha using hstratum
  choose R hR _ _ hcert using fun z =>
    exists_actualZeroSlice_all_measurable_subcells_area_certificate
      data hclean howner (alpha z) (halpha z)
  choose ε hε himage using fun z =>
    exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_radius
      data hclean howner (alpha z) (halpha z) (R z) (hR z)
  let commonWindow : data.zeroFibre → Set Plane := fun z => ball z (ε z)
  have hopen : ∀ z, IsOpen (commonWindow z) := fun _ => isOpen_ball
  have hmem : ∀ z, (z : Plane) ∈ commonWindow z :=
    fun z => mem_ball_self (hε z)
  obtain ⟨centers, _, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set Plane := fun i =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
  let B : ℕ → Set Plane := fun i => disjointifyCover U i ∩ data.zeroFibre
  have hzero : MeasurableSet data.zeroFibre := by
    rw [data.zeroFibre_eq_iUnion]
    exact MeasurableSet.iUnion fun beta => data.stratum_measurable beta
  have hB : ∀ i, MeasurableSet (B i) := fun i => (hD i).inter hzero
  let cell : (i : ℕ) → Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (centers i))
        (centers i)).toLinearMap.ker) := fun i =>
    closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (centers i) (centers i)).snd (R (centers i)) ∩
      (actualZeroSlice data hclean (centers i)) ⁻¹' B i
  have hcell : ∀ i, MeasurableSet (cell i) := by
    intro i
    exact measurableSet_inter_preimage_of_continuousOn
      _ isClosed_closedBall.measurableSet _
      ((hcert (centers i) _ Subset.rfl isClosed_closedBall.measurableSet).1)
      _ (hB i)
  have himageEq : ∀ i, actualZeroSlice data hclean (centers i) '' cell i = B i := by
    intro i
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact ht.2
    · intro y hy
      have hyU : y ∈ U i := hsub i hy.1
      have hyball : y ∈ commonWindow (centers i) := hyU.2
      rcases himage (centers i) ⟨hyball, hy.2⟩ with ⟨t, htR, hty⟩
      have htB : t ∈ (actualZeroSlice data hclean (centers i)) ⁻¹' B i := by
        change actualZeroSlice data hclean (centers i) t ∈ B i
        rw [hty]
        exact hy
      exact ⟨t, ⟨htR, htB⟩, hty⟩
  let anchored : ZeroFibreAnchoredSliceAllocation data hclean :=
    { center := centers
      ambientCell := disjointifyCover U
      tangentCell := cell
      ambient_measurable := hD
      ambient_pairwise_disjoint := hdisjoint
      zeroFibre_covered := hcover
      tangent_measurable := hcell
      slice_image_eq := by simpa only [B] using himageEq }
  let A : CertifiedRadiusAnchoredSliceAllocation data hclean :=
    { anchored := anchored
      radius := fun i => R (centers i)
      radius_pos := fun i => hR (centers i)
      tangent_subset := fun i _ ht => ht.1
      local_area := by
        intro i
        exact (hcert (centers i) (cell i) (fun _ ht => ht.1) (hcell i)).2.2.2.2.2 }
  let center : ℕ → Plane := fun i => (centers i : Plane)
  let sourceRadius : data.zeroFibre → ℝ := fun z =>
    1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner
      (chosenStratumOfZeroFibre data z)
      ⟨z, mem_chosenStratumOfZeroFibre data z⟩ : ℝ) + 1)
  let parentRadius : ℕ → ℝ := fun i => min (sourceRadius (centers i)) (ε (centers i))
  have hsource : ∀ z : data.zeroFibre,
      zeroFibreCanonicalSource data hclean howner z =
        ball (z : Plane) (sourceRadius z) := by
    intro z
    rfl
  have hUball : ∀ i, U i = ball (center i) (parentRadius i) := by
    intro i
    change zeroFibreCanonicalSource data hclean howner (centers i) ∩
      commonWindow (centers i) = ball (center i) (parentRadius i)
    rw [hsource (centers i)]
    exact sameCenter_ball_inter_eq_ball_min _ _ _
  refine ⟨⟨A, center, parentRadius, ?_⟩⟩
  intro i
  change disjointifyCover U i = disjointifyCover (ballParent center parentRadius) i
  congr 1
  funext k
  exact hUball k

/-- For the literal affine NSR-S model there exists an actual certified
allocation whose finite head approximates the full normalized likelihood.
The witness is the ball-provenance construction above; no caller tail,
indicator-trace, or `G_q` coefficient identity is assumed. -/
theorem exists_affineCertifiedAllocation_actualFiniteHead :
    ∃ A : CertifiedRadiusAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility,
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        dist
          ((∫ z : Plane,
            residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
              ∂affineSheetStandardGaussianPrior) / epsilon)
          (∑ i ∈ Finset.range N,
            (∫ z in A.anchored.ambientCell i,
              residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
                ∂affineSheetStandardGaussianPrior) / epsilon) < δ := by
  obtain ⟨P⟩ := exists_affineCertifiedBallProvenance
  refine ⟨P.allocation, ?_⟩
  intro δ hδ
  apply exists_eventual_affine_certifiedHead_fullEvidence_dist_lt P.allocation ?_ hδ
  intro i
  rw [certifiedGlobalCell, P.ambient_eq_disjointifiedBall i]
  exact hasAENormalIndicatorTrace_disjointifiedBall P.center P.parentRadius i

end
end VPSP.N2AffineCertifiedBallProvenanceConstructor20260927

#print axioms VPSP.N2AffineCertifiedBallProvenanceConstructor20260927.exists_affineCertifiedBallProvenance
#print axioms VPSP.N2AffineCertifiedBallProvenanceConstructor20260927.exists_affineCertifiedAllocation_actualFiniteHead
