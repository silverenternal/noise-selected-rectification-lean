import Research.NoiseSelectedRectification.N1GeneralFixedSliceRefinedSubcellArea20260925
import Research.NoiseSelectedRectification.G1_2CommonWindowAmbientNeighborhood20260921
import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921
import Research.NoiseSelectedRectification.G1_2JointRefinementPreimageMeasurability20260924
import Research.NoiseSelectedRectification.P2NSRSZeroFibreKernelRankPartition20260921

/-!
# Anchored allocation retaining certified tangent radii

The certified tangent radius is selected before the ambient Lindelof cover.
Each refined ambient cell is then pulled back inside that exact closed ball,
so the resulting allocation retains the containment needed by the measurable
subcell area theorem.
-/

namespace VPSP.N1CertifiedRadiusAnchoredAllocation20260925

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal BigOperators
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P1CleanStratumLocalRecognition VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedSourceCommonWindow VPSP.P2NSRSLocalChart
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.N1GeneralFixedSliceRefinedSubcellArea20260925
open VPSP.G1_2ZeroFibreAnchoredSliceAllocation20260923
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921
open VPSP.G1_2JointRefinementPreimageMeasurability20260924
open VPSP.P2NSRSCountableTangentBallAreaReassembly20260921
open VPSP.P2NSRSZeroFibreKernelRankPartition20260921

noncomputable section

set_option maxHeartbeats 800000

/-- Any caller-supplied positive tangent radius can be imposed on the local
zero-fibre section by shrinking the ambient ball before taking the cover. -/
theorem exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_radius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (R : ℝ) (hR : 0 < R) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ ε > 0, Metric.ball x ε ∩ data.zeroFibre ⊆
      actualZeroSlice data hclean x '' closedBall p0.snd R := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  obtain ⟨r0, hr0, _, _, _, hcommon⟩ :=
    exists_owned_common_euclidean_topological_zeroSlice_window
      data hclean howner alpha hx
  obtain ⟨ρ, c, hρ, _hc, hsource, _hdet, hrecognition⟩ :=
    exists_local_targetFibreC1COVCell data hclean alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward hf x).symm
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let q := min r0 R
  have hq : 0 < q := lt_min hr0 hR
  have hp0 : chart x = p0 :=
    euclideanRankSelectedProductChart_apply data.forward hf x x
  have hnear : chart ⁻¹' ball p0 q ∈ 𝓝 x := by
    rw [← hp0]
    exact chart.continuousAt (hsource (mem_ball_self hρ)) |>.preimage_mem_nhds
      (ball_mem_nhds _ hq)
  obtain ⟨σ, hσ, hballσ⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ρ σ
  have hε : 0 < ε := lt_min hρ hσ
  refine ⟨ε, hε, ?_⟩
  rintro z ⟨hzball, hzzero⟩
  have hzρ : z ∈ ball x ρ := ball_subset_ball (min_le_left _ _) hzball
  have hzσ : z ∈ ball x σ := ball_subset_ball (min_le_right _ _) hzball
  have hzsource : z ∈ chart.source := hsource hzρ
  have hzcoord : chart z ∈ ball p0 q := hballσ hzσ
  have hzrange := (hrecognition z hzρ).mp (sub_eq_zero.mp hzzero)
  have hp0fst : p0.fst = derivativeRangeProjection
      (fderiv ℝ data.forward x) data.target := by
    change derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  have hfst : (chart z).fst = p0.fst := by
    change (rankSelectedOrthogonalProductChart data.forward hf x z).fst =
      derivativeRangeProjection (fderiv ℝ data.forward x) (data.forward x)
    exact hzrange.1
  let t := (chart z).snd
  have hcoord : WithLp.toLp 2 (p0.fst, t) = chart z := by
    apply WithLp.ofLp_injective
    change (p0.fst, t) = (chart z).ofLp
    apply Prod.ext
    · exact hfst.symm.trans (WithLp.ofLp_fst (chart z)).symm
    · exact (WithLp.ofLp_snd (chart z)).symm
  have htR : t ∈ closedBall p0.snd R := by
    rw [mem_closedBall]
    have hp0pair : WithLp.toLp 2 (p0.fst, p0.snd) = p0 := by
      apply WithLp.ofLp_injective
      exact Prod.eta _
    have heq : WithLp.toLp 2 (p0.fst, t) - p0 =
        WithLp.toLp 2 (0, t - p0.snd) := by
      rw [← hp0pair, ← WithLp.toLp_sub]
      congr 1
      ext <;> simp
    have hdist : dist t p0.snd = dist (chart z) p0 := by
      rw [← hcoord, dist_eq_norm, dist_eq_norm, heq, WithLp.norm_toLp_snd]
    rw [hdist]
    exact (mem_ball.mp hzcoord).le.trans (min_le_right r0 R)
  refine ⟨t, htR, ?_⟩
  have ht0 : WithLp.toLp 2 (p0.fst, t) ∈ closedBall p0 r0 := by
    rw [hcoord]
    exact (mem_ball.mp hzcoord).le.trans (min_le_left _ _)
  rw [hcommon t ht0 |>.1, hcoord]
  exact chart.left_inv hzsource

/-- An anchored zero-fibre allocation together with the exact certified
radius used before selecting each of its tangent cells. -/
structure CertifiedRadiusAnchoredSliceAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) where
  anchored : ZeroFibreAnchoredSliceAllocation data hclean
  radius : ℕ → ℝ
  radius_pos : ∀ i, 0 < radius i
  tangent_subset : ∀ i, anchored.tangentCell i ⊆ closedBall
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (anchored.center i : NSRSAmbient d)
        (anchored.center i : NSRSAmbient d)).snd (radius i)
  local_area : ∀ i,
    Measure.euclideanHausdorffMeasure
      (Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward
        (anchored.center i : NSRSAmbient d))
        (anchored.center i : NSRSAmbient d)).toLinearMap.ker)
      (actualZeroSlice data hclean (anchored.center i : NSRSAmbient d) ''
        anchored.tangentCell i) =
      ∫⁻ t in anchored.tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean
          (anchored.center i : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (anchored.center i : NSRSAmbient d)
              (anchored.center i : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward
            (anchored.center i : NSRSAmbient d))
            (anchored.center i : NSRSAmbient d)).toLinearMap.ker))

/-- The ownership-refined disjoint cover can be constructed while retaining
the independently certified tangent radii. -/
theorem exists_certifiedRadiusAnchoredSliceAllocation
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) :
    Nonempty (CertifiedRadiusAnchoredSliceAllocation data hclean) := by
  classical
  have hstratum : ∀ z : data.zeroFibre, ∃ alpha : ι,
      (z : NSRSAmbient d) ∈ data.stratum alpha := by
    intro z
    have hz : (z : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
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
  let commonWindow : data.zeroFibre → Set (NSRSAmbient d) := fun z => ball z (ε z)
  have hopen : ∀ z, IsOpen (commonWindow z) := fun _ => isOpen_ball
  have hmem : ∀ z, (z : NSRSAmbient d) ∈ commonWindow z :=
    fun z => mem_ball_self (hε z)
  obtain ⟨centers, _, hD, hdisjoint, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set (NSRSAmbient d) := fun i =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers i)
  let B : ℕ → Set (NSRSAmbient d) := fun i => disjointifyCover U i ∩ data.zeroFibre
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
  exact ⟨A⟩

/-- With common normal rank, the radius-compatible allocation gives the
unconditional refined-subcell Hausdorff area assembly. -/
theorem exists_certifiedRadiusAnchoredSliceAllocation_area_assembly_of_common_normalRank
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) (q : ℕ)
    (hrank : ∀ z : data.zeroFibre, data.normalRank (z : NSRSAmbient d) = q) :
    ∃ A : CertifiedRadiusAnchoredSliceAllocation data hclean, ∃ n : ℕ,
      Measure.euclideanHausdorffMeasure n data.zeroFibre = ∑' i,
        ∫⁻ t in A.anchored.tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean
            (A.anchored.center i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
                (A.anchored.center i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n) := by
  obtain ⟨A⟩ := exists_certifiedRadiusAnchoredSliceAllocation data hclean howner hne
  obtain ⟨n, hdim⟩ := exists_common_tangentKer_dimension_of_common_normalRank
    data hclean hne q hrank
  refine ⟨A, n, ?_⟩
  apply euclideanHausdorffMeasure_zeroFibre_eq_tsum_of_refined_actualSlice_area
    data hclean n (fun i => (A.anchored.center i : NSRSAmbient d))
      A.anchored.tangentCell A.anchored.ambientCell (fun i =>
        ∫⁻ t in A.anchored.tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean
            (A.anchored.center i : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (A.anchored.center i : NSRSAmbient d)
                (A.anchored.center i : NSRSAmbient d)).fst, t)))
          ∂(Measure.euclideanHausdorffMeasure n))
  · exact A.anchored.ambient_measurable
  · exact A.anchored.ambient_pairwise_disjoint
  · exact A.anchored.zeroFibre_covered
  · exact A.anchored.slice_image_eq
  · intro i
    simpa only [hdim (A.anchored.center i)] using A.local_area i

#print axioms exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_radius
#print axioms exists_certifiedRadiusAnchoredSliceAllocation
#print axioms exists_certifiedRadiusAnchoredSliceAllocation_area_assembly_of_common_normalRank

end
end VPSP.N1CertifiedRadiusAnchoredAllocation20260925
