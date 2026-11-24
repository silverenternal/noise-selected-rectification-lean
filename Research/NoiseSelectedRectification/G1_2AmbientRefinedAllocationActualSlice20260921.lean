import Research.NoiseSelectedRectification.G1_2CommonWindowAmbientNeighborhood20260921
import Research.NoiseSelectedRectification.G1_2RefinedSourceWindowCountableAllocation20260921

/-!
# Ambient-window allocation with local actual-slice image certificates

This atom joins the newly available pointwise ambient ball theorem to the
Lindelöf/disjointification layer.  A deterministic choice of one literal
stratum at each zero-fibre point supplies a ball-valued common window.  The
allocated ambient cells retain a forward image certificate only after being
restricted back to the zero fibre; ambient allocation cells themselves contain
non-fibre points and cannot be images of `actualZeroSlice`.
-/

namespace VPSP.G1_2AmbientRefinedAllocationActualSlice20260921

open Filter Metric Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea
open VPSP.G1_2CommonWindowAmbientNeighborhood20260921
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G1_2RefinedSourceWindowCountableAllocation20260921

noncomputable section

private theorem zeroFibre_point_has_literal_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : data.zeroFibre) :
    ∃ alpha : ι, (x : NSRSAmbient d) ∈ data.stratum alpha := by
  have hx : (x : NSRSAmbient d) ∈ ⋃ alpha, data.stratum alpha := by
    rw [← data.zeroFibre_eq_iUnion]
    exact x.property
  rcases Set.mem_iUnion.mp hx with ⟨alpha, halpha⟩
  exact ⟨alpha, halpha⟩

/-- The local ambient-ball construction really supplies the open common-window
input of the countable refined allocation theorem.  The final component keeps
its exact slice-image source set, rather than silently discarding the chart
radius chosen at the centre. -/
theorem exists_ambient_commonWindow_with_zeroFibre_slice_image
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    ∃ commonWindow : data.zeroFibre → Set (NSRSAmbient d),
      (∀ x, IsOpen (commonWindow x)) ∧
      (∀ x, (x : NSRSAmbient d) ∈ commonWindow x) ∧
      ∀ x : data.zeroFibre, ∃ alpha : ι, (x : NSRSAmbient d) ∈ data.stratum alpha ∧
        ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
        commonWindow x ⊆
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)).source ∧
        commonWindow x = Metric.ball (x : NSRSAmbient d) ε ∧
        (commonWindow x ∩ data.zeroFibre) ⊆
          actualZeroSlice data hclean (x : NSRSAmbient d) ''
            {t | WithLp.toLp 2
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
                (x : NSRSAmbient d)).fst, t) ∈
                Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
                    (x : NSRSAmbient d)) r} := by
  choose alpha hxalpha using fun x : data.zeroFibre =>
    zeroFibre_point_has_literal_stratum data x
  choose r ε hr hε hsource hcoord himage using fun x : data.zeroFibre =>
    exists_owned_ambient_ball_zeroFibre_subset_actualZeroSlice_image
      data hclean howner (alpha x) (hxalpha x)
  let commonWindow : data.zeroFibre → Set (NSRSAmbient d) :=
    fun x => Metric.ball (x : NSRSAmbient d) (ε x)
  refine ⟨commonWindow, ?_, ?_, ?_⟩
  · intro x
    exact Metric.isOpen_ball
  · intro x
    exact Metric.mem_ball_self (hε x)
  · intro x
    refine ⟨alpha x, hxalpha x, r x, ε x, hr x, hε x, ?_, rfl, ?_⟩
    · simpa only [commonWindow] using hsource x
    · simpa only [commonWindow] using himage x

/-- Combining the local ambient balls with the countable disjointification
produces a genuine countable Borel allocation of the literal zero fibre.
For every selected centre, the zero-fibre restriction of the allocated cell
has a forward `actualZeroSlice` image certificate. -/
theorem exists_enumerated_disjoint_ambient_refined_allocation_with_slice_images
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
      (∀ n, ∃ alpha : ι, (centers n : NSRSAmbient d) ∈ data.stratum alpha ∧
        ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧
        disjointifyCover U n ⊆
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) (centers n : NSRSAmbient d)).source ∧
        (disjointifyCover U n ∩ data.zeroFibre) ⊆
          actualZeroSlice data hclean (centers n : NSRSAmbient d) ''
            {t | WithLp.toLp 2
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (centers n : NSRSAmbient d)
                (centers n : NSRSAmbient d)).fst, t) ∈
                Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) (centers n : NSRSAmbient d)
                    (centers n : NSRSAmbient d)) r}) := by
  obtain ⟨commonWindow, hopen, hmem, hslice⟩ :=
    exists_ambient_commonWindow_with_zeroFibre_slice_image data hclean howner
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
    obtain ⟨alpha, halpha, r, ε, hr, hε, hsource, hwindow, himage⟩ := hslice (centers n)
    refine ⟨alpha, halpha, r, ε, hr, hε, ?_, ?_⟩
    · intro z hz
      exact hsource (hsub n hz).2
    · intro z hz
      apply himage
      refine ⟨?_, hz.2⟩
      have hzU : z ∈ U n := hsub n hz.1
      exact hzU.2

end
end VPSP.G1_2AmbientRefinedAllocationActualSlice20260921

#print axioms VPSP.G1_2AmbientRefinedAllocationActualSlice20260921.exists_ambient_commonWindow_with_zeroFibre_slice_image
#print axioms VPSP.G1_2AmbientRefinedAllocationActualSlice20260921.exists_enumerated_disjoint_ambient_refined_allocation_with_slice_images
