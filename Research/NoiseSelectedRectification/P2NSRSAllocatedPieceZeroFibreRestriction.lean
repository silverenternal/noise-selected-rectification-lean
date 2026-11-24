import Research.NoiseSelectedRectification.P2NSRSCountableActualZeroSliceAreaAssembly
import Research.NoiseSelectedRectification.P2NSRSNearLevelFrozenGramInterface

/-!
# Zero-fibre restriction of allocated rectangle pieces

The ambient allocated rectangle pieces contain normal points, so they cannot
in general equal actual zero-slice images.  Their literal physical bases are,
however, exactly their restrictions to the zero fibre.  This module isolates
that exact identity and supplies the weakest chart-realization interface that
feeds the existing countable physical-base area aggregation: one only needs to
realize each *physical base*, not its ambient normal thickening, by an actual
zero-slice image.
-/

namespace VPSP.P2NSRSAllocatedPieceZeroFibreRestriction

open MeasureTheory Set Metric
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSPhysicalBaseIncidence
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSActualZeroSlicePhysicalBaseArea
open VPSP.P2NSRSCountablePhysicalBaseAreaAggregation

noncomputable section

/-- The physical base of an allocated rectangle piece is exactly its literal
zero-fibre restriction.  This removes all off-fibre normal points before any
attempt to compare the piece with an actual zero slice. -/
theorem canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) :
    canonicalOwnedPhysicalBase data
      (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n) =
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre := by
  ext z
  constructor
  · rintro ⟨hz, htarget⟩
    refine ⟨hz, ?_⟩
    change data.residual z = 0
    change data.forward z - data.target = 0
    exact sub_eq_zero.mpr htarget
  · rintro ⟨hz, hzero⟩
    refine ⟨hz, ?_⟩
    change data.residual z = 0 at hzero
    exact sub_eq_zero.mp hzero

/-- Because the promoted allocation covers the zero fibre, restricting an
allocated rectangle piece to that fibre discards the allocation-region factor:
it is precisely the corresponding disjointified rectangle restricted to the
fibre. -/
theorem nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_disjointify_restriction
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) (n : ℕ) :
    nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
      data.zeroFibre =
      disjointifyCover rectangle n ∩ data.zeroFibre := by
  ext z
  constructor
  · rintro ⟨⟨hregion, hrectangle⟩, hzero⟩
    exact ⟨hrectangle, hzero⟩
  · rintro ⟨hrectangle, hzero⟩
    exact ⟨⟨zeroFibre_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hzero, hrectangle⟩, hzero⟩

/-- A rectangle cover of the literal fibre induces an exact countable,
pairwise-disjoint reassembly after zero-fibre restriction. -/
theorem zeroFibre_eq_iUnion_nearLevelAllocatedRectanglePiece_inter
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hcover : data.zeroFibre ⊆ ⋃ n, rectangle n) :
    data.zeroFibre = ⋃ n,
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre := by
  ext z
  constructor
  · intro hzero
    have hzrect : z ∈ ⋃ n, rectangle n := hcover hzero
    have hzdisjoint : z ∈ ⋃ n, disjointifyCover rectangle n := by
      rw [iUnion_disjointifyCover_eq]
      exact hzrect
    rcases Set.mem_iUnion.1 hzdisjoint with ⟨n, hn⟩
    exact Set.mem_iUnion.2 ⟨n, by
      rw [nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_disjointify_restriction
        data hclean howner hnonescape hne rectangle n]
      exact ⟨hn, hzero⟩⟩
  · rintro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
    exact hn.2

/-- The zero-fibre restrictions inherit exact pairwise disjointness from the
ambient rectangle allocation. -/
theorem pairwiseDisjoint_nearLevelAllocatedRectanglePiece_inter_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    Pairwise (Function.onFun Disjoint (fun n =>
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle n ∩
        data.zeroFibre)) := by
  intro i j hij
  exact (pairwiseDisjoint_nearLevelAllocatedRectanglePiece
    data hclean howner hnonescape hne rectangle hij).mono inter_subset_left inter_subset_left

/-- This is the usable zero-fibre replacement for the impossible ambient
piece/image hypothesis.  If each literal physical base is realized by a
local actual zero-slice image, its Hausdorff areas assemble exactly. -/
theorem exists_countable_actualZeroSlice_physicalBase_area_assembly_of_base_images
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d))
    (hrectangle : ∀ n, MeasurableSet (rectangle n)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker
    ∃ r > 0, ∀ tangentCell : ℕ → Set
      ((fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker),
      (∀ i, tangentCell i ⊆ closedBall p0.snd r) →
      (∀ i, MeasurableSet (tangentCell i)) →
      (∀ i, canonicalOwnedPhysicalBase data
        (nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i) =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell i) →
      Measure.euclideanHausdorffMeasure n (canonicalOwnedPhysicalBase data
        (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∩ ⋃ i, rectangle i)) =
        ∑' i, ∫⁻ t in tangentCell i, ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            (p0.fst, t))) ∂(Measure.euclideanHausdorffMeasure n) := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ :=
    exists_owned_actualZeroSlice_physicalBase_area_formula data hclean
      (x : NSRSAmbient d) howner alpha x.property
  refine ⟨r, hr, ?_⟩
  intro tangentCell hsub hmeas himage
  apply physicalBaseArea_eq_tsum_of_local_area_identifications
    data hclean howner hnonescape hne rectangle hrectangle
    (Measure.euclideanHausdorffMeasure _) (fun i =>
      ∫⁻ t in tangentCell i, ENNReal.ofReal
        (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
          ((euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)).fst, t)))
        ∂(Measure.euclideanHausdorffMeasure _))
  intro i
  obtain ⟨hbase, harea⟩ := hlocal (tangentCell i) (hsub i) (hmeas i)
  rw [himage i]
  rw [hbase] at harea
  exact harea

end
end VPSP.P2NSRSAllocatedPieceZeroFibreRestriction

#print axioms VPSP.P2NSRSAllocatedPieceZeroFibreRestriction.canonicalOwnedPhysicalBase_nearLevelAllocatedRectanglePiece_eq_zeroFibre_restriction
#print axioms VPSP.P2NSRSAllocatedPieceZeroFibreRestriction.nearLevelAllocatedRectanglePiece_inter_zeroFibre_eq_disjointify_restriction
#print axioms VPSP.P2NSRSAllocatedPieceZeroFibreRestriction.zeroFibre_eq_iUnion_nearLevelAllocatedRectanglePiece_inter
#print axioms VPSP.P2NSRSAllocatedPieceZeroFibreRestriction.exists_countable_actualZeroSlice_physicalBase_area_assembly_of_base_images
