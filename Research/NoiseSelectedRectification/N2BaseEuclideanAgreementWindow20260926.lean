import Research.NoiseSelectedRectification.N2SelectedCellEuclideanInverseAgreement20260926

/-!
# A Euclidean agreement window at each canonical stratum base

The strict Euclidean inverse and the topological chart inverse agree on an
open coordinate ball at every canonical base.  Pulling this ball back through
the actual `C¹` coordinate and intersecting the certified canonical source
gives an open, owned physical window containing that base.  This construction
is made before any countable selection or disjointification.
-/

namespace VPSP.N2BaseEuclideanAgreementWindow20260926

open Set Metric
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalGridCOV
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The physical pullback of the strict-inverse agreement ball, restricted to
the existing owned canonical source at a stratum base. -/
def canonicalEuclideanAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) (r : ℝ) : Set (NSRSAmbient d) :=
  canonicalSourceOfIndex data hclean howner i ∩
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d)) ⁻¹'
      ball (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d)
        (i.2 : NSRSAmbient d)) r

theorem isOpen_canonicalEuclideanAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) (r : ℝ) :
    IsOpen (canonicalEuclideanAgreementWindow data hclean howner i r) := by
  unfold canonicalEuclideanAgreementWindow
  apply (isOpen_canonicalSourceOfIndex data hclean howner i).inter
  exact Metric.isOpen_ball.preimage
    (contDiff_euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d)).continuous

theorem mem_canonicalEuclideanAgreementWindow_base
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) {r : ℝ} (hr : 0 < r) :
    (i.2 : NSRSAmbient d) ∈ canonicalEuclideanAgreementWindow data hclean howner i r := by
  constructor
  · exact mem_reciprocalGridCanonicalOwnedCOVCellSource data hclean howner i.1 i.2
  · exact Metric.mem_ball_self hr

theorem canonicalEuclideanAgreementWindow_subset_source
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) (r : ℝ) :
    canonicalEuclideanAgreementWindow data hclean howner i r ⊆
      canonicalSourceOfIndex data hclean howner i := inter_subset_left

theorem exists_canonicalEuclideanAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) :
    ∃ r : ℝ, 0 < r ∧
      IsOpen (canonicalEuclideanAgreementWindow data hclean howner i r) ∧
      MeasurableSet (canonicalEuclideanAgreementWindow data hclean howner i r) ∧
      (i.2 : NSRSAmbient d) ∈ canonicalEuclideanAgreementWindow data hclean howner i r ∧
      (∀ z ∈ canonicalEuclideanAgreementWindow data hclean howner i r,
        data.forward z = data.target ↔ z ∈ data.stratum i.1) ∧
      (∀ z ∈ canonicalEuclideanAgreementWindow data hclean howner i r,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d)
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d) z) =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d)).symm
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (i.2 : NSRSAmbient d) z)) := by
  let x : NSRSAmbient d := i.2
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  have h := eventuallyEq_euclideanLocalInverse_euclideanChart_symm
    data.forward hf x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, isOpen_canonicalEuclideanAgreementWindow data hclean howner i r,
    (isOpen_canonicalEuclideanAgreementWindow data hclean howner i r).measurableSet,
    mem_canonicalEuclideanAgreementWindow_base data hclean howner i hr, ?_, ?_⟩
  · intro z hz
    exact reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum
      data hclean howner i.1 i.2 hz.1
  · intro z hz
    exact hball hz.2

/-- Choose the germ radius before selecting any countable subcover. -/
noncomputable def canonicalEuclideanAgreementRadius
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) : ℝ :=
  Classical.choose (exists_canonicalEuclideanAgreementWindow data hclean howner i)

def canonicalSelectedAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) : Set (NSRSAmbient d) :=
  canonicalEuclideanAgreementWindow data hclean howner i
    (canonicalEuclideanAgreementRadius data hclean howner i)

theorem isOpen_canonicalSelectedAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (i : CanonicalSourceIndex data) :
    IsOpen (canonicalSelectedAgreementWindow data hclean howner i) :=
  (Classical.choose_spec
    (exists_canonicalEuclideanAgreementWindow data hclean howner i)).2.1

/-- Every zero-fibre point is the base of one selected agreement window. -/
theorem zeroFibre_subset_iUnion_canonicalSelectedAgreementWindow
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) :
    data.zeroFibre ⊆ ⋃ i : CanonicalSourceIndex data,
      canonicalSelectedAgreementWindow data hclean howner i := by
  intro z hz
  rw [data.zeroFibre_eq_iUnion] at hz
  obtain ⟨alpha, hz⟩ := Set.mem_iUnion.mp hz
  let i : CanonicalSourceIndex data := ⟨alpha, ⟨z, hz⟩⟩
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  exact (Classical.choose_spec
    (exists_canonicalEuclideanAgreementWindow data hclean howner i)).2.2.2.1

end

end VPSP.N2BaseEuclideanAgreementWindow20260926

#print axioms VPSP.N2BaseEuclideanAgreementWindow20260926.exists_canonicalEuclideanAgreementWindow
