import Research.NoiseSelectedRectification.P2NSRSCountableActualZeroSliceAreaAssembly
import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Allocated-piece / actual-zero-slice obstruction

An actual zero slice lies in the literal target fibre on the owned tangent
ball supplied by the NSR-S local geometry.  Therefore an allocated rectangle
piece can equal such an image only when that *ambient* allocated piece itself
is contained in the zero fibre.  The promoted near-level allocation has no
such conclusion: its cells also contain nonzero normal points.

The final theorem instantiates the elementary obstruction with the checked
least-index two-rectangle model.  It is deliberately a set-theoretic boundary:
it says precisely why an exact allocated-piece = zero-slice-image bridge cannot
be inferred from disjointification alone.  It does not rule out a separately
proved zero-fibre restriction or a cross-cell transport construction.
-/

namespace VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction

open MeasureTheory Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSAllocatedRectangleIntersection
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualTangentSliceArea
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- On the local tangent ball furnished by the actual NSR-S inverse chart,
all actual zero-slice image points satisfy the literal target equation. -/
theorem exists_owned_actualZeroSlice_image_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      actualZeroSlice data hclean (x : NSRSAmbient d) '' cell ⊆ data.zeroFibre := by
  dsimp only
  obtain ⟨r, hr, hlocal⟩ := exists_owned_actualZeroSlice_area_formula data hclean
    (x : NSRSAmbient d) howner alpha x.property
  refine ⟨r, hr, ?_⟩
  intro cell hcell hmeas z hz
  rcases hz with ⟨t, ht, rfl⟩
  obtain ⟨hstratum, _⟩ := hlocal.2 cell hcell hmeas
  change data.forward (actualZeroSlice data hclean (x : NSRSAmbient d) t) - data.target = 0
  exact sub_eq_zero.mpr (forward_eq_target_of_mem_stratum data alpha (hstratum t ht))

/-- Exact realization of an allocated ambient rectangle piece by one local
actual zero slice forces the whole allocated piece into the literal fibre. -/
theorem exists_allocatedRectanglePiece_eq_actualZeroSlice_image_imp_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (x : data.stratum alpha)
    (rectangle : ℕ → Set (NSRSAmbient d)) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) (x : NSRSAmbient d)
    ∃ r > 0, ∀ i cell, cell ⊆ closedBall p0.snd r → MeasurableSet cell →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i =
        actualZeroSlice data hclean (x : NSRSAmbient d) '' cell →
      nearLevelAllocatedRectanglePiece data hclean howner hnonescape hne rectangle i ⊆
        data.zeroFibre := by
  dsimp only
  obtain ⟨r, hr, hslice⟩ := exists_owned_actualZeroSlice_image_subset_zeroFibre
    data hclean howner alpha x
  refine ⟨r, hr, ?_⟩
  intro i cell hcell hmeas heq
  rw [heq]
  exact hslice cell hcell hmeas

/-- A nonempty set disjoint from a proposed zero fibre cannot be an image of
any map whose values lie in that fibre. -/
theorem not_eq_image_of_image_subset_and_disjoint
    {X Y : Type*} (f : X → Y) (s fibre : Set Y)
    (himage : Set.range f ⊆ fibre) (hdisjoint : Disjoint s fibre)
    (hs : s.Nonempty) :
    s ≠ f '' Set.univ := by
  intro heq
  rcases hs with ⟨z, hz⟩
  have hzimage : z ∈ f '' Set.univ := heq ▸ hz
  rcases hzimage with ⟨t, -, rfl⟩
  exact Set.disjoint_left.1 hdisjoint hz (himage ⟨t, rfl⟩)

/-- The least-index cell `D1` cannot even be contained in an image of a
zero-fibre-valued map.  This is the direction required by the proposed
forward allocated-piece-to-slice realization, so it directly rules out
deriving that forward inclusion from least-index allocation facts alone. -/
theorem D1_not_subset_image_of_zeroFibre_valued_map
    {X : Type*} (f : X → ℝ × ℝ)
    (himage : Set.range f ⊆ zeroFibre) :
    ¬ D1 ⊆ f '' Set.univ := by
  intro hsub
  have hD1 : (0, (3 / 2 : ℝ)) ∈ D1 := by
    constructor
    · constructor <;> norm_num [U1]
    · intro hU0
      have hge : (1 : ℝ) ≤ 3 / 2 := by norm_num
      exact (not_lt_of_ge hge) hU0.2.2
  rcases hsub hD1 with ⟨t, -, hvalue⟩
  have hzero : f t ∈ zeroFibre := himage ⟨t, rfl⟩
  have hdisjoint : Disjoint D1 zeroFibre := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact D1_inter_zeroFibre_eq_empty
  exact Set.disjoint_left.1 hdisjoint hD1 (hvalue ▸ hzero)

/-- The checked least-index cell `D1` is a minimal sharp obstruction: since
it is nonempty and has empty intersection with the zero fibre, it cannot be
the image of any zero-fibre-valued slice map. -/
theorem D1_not_eq_image_of_zeroFibre_valued_map
    {X : Type*} (f : X → ℝ × ℝ)
    (himage : Set.range f ⊆ zeroFibre) :
    D1 ≠ f '' Set.univ := by
  apply not_eq_image_of_image_subset_and_disjoint f D1 zeroFibre himage
  · rw [Set.disjoint_iff_inter_eq_empty]
    exact D1_inter_zeroFibre_eq_empty
  · refine ⟨(0, 3 / 2), ?_⟩
    constructor
    · constructor <;> norm_num [U1]
    · intro hU0
      have hge : (1 : ℝ) ≤ 3 / 2 := by norm_num
      exact (not_lt_of_ge hge) hU0.2.2

end
end VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction

#print axioms VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction.exists_owned_actualZeroSlice_image_subset_zeroFibre
#print axioms VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction.exists_allocatedRectanglePiece_eq_actualZeroSlice_image_imp_subset_zeroFibre
#print axioms VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction.D1_not_subset_image_of_zeroFibre_valued_map
#print axioms VPSP.P2NSRSAllocatedPieceActualZeroSliceObstruction.D1_not_eq_image_of_zeroFibre_valued_map
