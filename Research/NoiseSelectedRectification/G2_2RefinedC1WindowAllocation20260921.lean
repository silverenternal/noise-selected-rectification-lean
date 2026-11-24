import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921
import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity
import Research.NoiseSelectedRectification.P2NSRSLocalChart

/-!
# Countable refined allocation inside Euclidean inverse `C¹` windows

For every literal zero-fibre centre this file shrinks an ambient common window
so its Euclidean chart image lies in a ball where the strict Euclidean inverse
agrees with the IFT inverse and is `C¹`.  The existing Lindelöf allocation can
then be run with those windows.  Thus each allocated Borel cell has the
coordinate-window containment required by the actual-cell COV transport.
-/

namespace VPSP.G2_2RefinedC1WindowAllocation20260921

open Filter Metric Set Topology
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalRecognition VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseRegularity
open VPSP.P2NSRSLocalChart
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

noncomputable section

/-- An owned literal centre has an ambient ball whose Euclidean coordinate
image is contained in one strict-inverse agreement/C¹ ball.  The separate
COV-source radius is retained to ensure the partial chart is valid throughout
the ambient ball. -/
theorem exists_owned_ambient_ball_preimage_euclideanInverseC1Ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let chart := euclideanRankSelectedProductChart data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
      ball x ε ⊆ chart.source ∧
      ball x ε ⊆ chart ⁻¹' ball q0 r ∧
      ball q0 r ⊆ chart.target ∧
      ∀ q ∈ ball q0 r,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          chart.symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x) q := by
  dsimp only
  obtain ⟨r, hr, htarget, hC1⟩ :=
    exists_owned_euclideanLocalInverseC1Ball data hclean howner alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm
  obtain ⟨ρ, c, hρ, _hc, hsource, _hdet, _hrecognition⟩ :=
    exists_local_targetFibreC1COVCell data hclean alpha hx
      (rankSelectedOrthogonalProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x).symm
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let q0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  have hp0 : chart x = q0 :=
    euclideanRankSelectedProductChart_apply data.forward
      (hclean.1.of_le (by norm_num)) x x
  have hnear : chart ⁻¹' ball q0 r ∈ 𝓝 x := by
    rw [← hp0]
    exact chart.continuousAt (hsource (Metric.mem_ball_self hρ)) |>.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr)
  obtain ⟨σ, hσ, hballσ⟩ := Metric.mem_nhds_iff.mp hnear
  let ε := min ρ σ
  have hε : 0 < ε := lt_min hρ hσ
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ := min_le_right _ _
  refine ⟨r, ε, hr, hε, ?_, ?_, htarget, ?_⟩
  · intro z hz
    exact hsource (Metric.ball_subset_ball hερ hz)
  · exact (Metric.ball_subset_ball hεσ).trans hballσ
  · intro q hq
    exact ⟨(hC1 q hq).1, (hC1 q hq).2.1⟩

private theorem zeroFibre_point_has_literal_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : data.zeroFibre) :
    ∃ alpha : ι, (x : NSRSAmbient d) ∈ data.stratum alpha := by
  have hx : (x : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
    rw [← data.zeroFibre_eq_iUnion]
    exact x.property
  rcases Set.mem_iUnion.mp hx with ⟨alpha, halpha⟩
  exact ⟨alpha, halpha⟩

/-- The refined-source Lindelöf allocation can be chosen so every allocated
cell is inside its centre's Euclidean inverse agreement/C¹ coordinate ball.
This is the missing window-containment input for
`integralOn_refinedSubcell_eq_euclideanInverseCOV_of_coordinate_window`.
The theorem deliberately leaves source containment to the refined-cell COV
entry theorem and does not claim an unconditional global transport formula. -/
theorem exists_enumerated_refinedSourceWindow_allocation_in_euclideanInverseC1Balls
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hne : data.zeroFibre.Nonempty) :
    ∃ commonWindow : data.zeroFibre → Set (NSRSAmbient d),
      ∃ centers : ℕ → data.zeroFibre,
      let U : ℕ → Set (NSRSAmbient d) := fun n =>
        refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
      (∀ n, IsOpen (U n)) ∧
      (∀ n, MeasurableSet (disjointifyCover U n)) ∧
      Pairwise (Function.onFun Disjoint (disjointifyCover U)) ∧
      data.zeroFibre ⊆ ⋃ n, disjointifyCover U n ∧
      (∀ n, ∃ r : ℝ, 0 < r ∧
        let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
        let chart := euclideanRankSelectedProductChart data.forward hf (centers n : NSRSAmbient d)
        let q0 := euclideanRankSelectedProductCoordinate data.forward hf
          (centers n : NSRSAmbient d) (centers n : NSRSAmbient d)
        let cell := disjointifyCover U n
        cell ⊆ chart.source ∧ cell ⊆ chart ⁻¹' ball q0 r ∧
        ball q0 r ⊆ chart.target ∧
        ∀ q ∈ ball q0 r,
          euclideanRankSelectedProductCoordinateLocalInverse data.forward hf
            (centers n : NSRSAmbient d) q = chart.symm q ∧
          ContDiffAt ℝ 1
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward hf
              (centers n : NSRSAmbient d)) q) := by
  choose alpha hxalpha using fun x : data.zeroFibre =>
    zeroFibre_point_has_literal_stratum data x
  choose r ε hr hε hsource hcoord htarget hC1 using fun x : data.zeroFibre =>
    exists_owned_ambient_ball_preimage_euclideanInverseC1Ball
      data hclean howner (alpha x) (hxalpha x)
  let commonWindow : data.zeroFibre → Set (NSRSAmbient d) :=
    fun x => ball (x : NSRSAmbient d) (ε x)
  have hopen : ∀ x, IsOpen (commonWindow x) := fun x => Metric.isOpen_ball
  have hmem : ∀ x, (x : NSRSAmbient d) ∈ commonWindow x := by
    intro x
    exact Metric.mem_ball_self (hε x)
  obtain ⟨centers, hopenU, hmeas, hdisj, hcover, hsub⟩ :=
    exists_enumerated_disjoint_refinedSourceWindow_cover_zeroFibre
      data hclean howner commonWindow hopen hmem hne
  let U : ℕ → Set (NSRSAmbient d) := fun n =>
    refinedSourceWindowNeighborhood data hclean howner commonWindow (centers n)
  refine ⟨commonWindow, centers, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [U] using hopenU
  · simpa only [U] using hmeas
  · simpa only [U] using hdisj
  · simpa only [U] using hcover
  · intro n
    refine ⟨r (centers n), hr (centers n), ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact hsource (centers n) (hsub n hz).2
    · intro z hz
      exact hcoord (centers n) (hsub n hz).2
    · exact htarget (centers n)
    · exact hC1 (centers n)

end

end VPSP.G2_2RefinedC1WindowAllocation20260921

#print axioms VPSP.G2_2RefinedC1WindowAllocation20260921.exists_owned_ambient_ball_preimage_euclideanInverseC1Ball
#print axioms VPSP.G2_2RefinedC1WindowAllocation20260921.exists_enumerated_refinedSourceWindow_allocation_in_euclideanInverseC1Balls
