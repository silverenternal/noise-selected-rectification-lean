import Research.NoiseSelectedRectification.G2_2AffineAlignedFirstNormalTubeCell20260924
import Research.NoiseSelectedRectification.G2_2CanonicalEuclideanCoordinateIdentification20260921
import Research.NoiseSelectedRectification.N1AffineCramerNormalGram20260924

/-!
# Exact cylinder-saturation boundary for the aligned affine first cell

This module isolates the one remaining set-theoretic obligation for the
literal aligned physical square to be a normal cylinder in its already fixed
selected rank chart.  The normal and tangent windows are the actual coordinate
projections of the same canonical coordinate subcell.  Hence rectangular
mixing of those projections is sufficient, and (because the stored centre is
in the square) necessary, for the requested cylindrical-domain certificate.

No physical cell, centre, chart, canonical coordinate, or measure is changed.
-/

namespace VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924

open Set
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSCylindricalNormalDomain
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSSourceLocalNormalSectionEstimate
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open VPSP.G2_2AffineSelectedSquareRawFrozenCOV20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineAlignedFirstNormalTubeCell20260924
open VPSP.G2_2CanonicalEuclideanCoordinateIdentification20260921
open VPSP.N1AffineCramerNormalGram20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- The exact canonical coordinate representative of the physical square
stored by `P`. -/
abbrev alignedCoordinateSubcell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :=
  canonicalOwnedCoordinateSubcell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility
    (P.R.A.allocation.anchored.center 0 : Plane) P.cell

/-- The normal projection of the literal coordinate subcell. -/
def alignedNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Set (SourceNormal affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
  {a | ∃ t, (a, t) ∈ alignedCoordinateSubcell P}

/-- The tangent projection of the literal coordinate subcell. -/
def alignedTangentWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Set (SourceTangent affineSheetNSRSSkeleton
      (P.R.A.allocation.anchored.center 0 : Plane)) :=
  {t | ∃ a, (a, t) ∈ alignedCoordinateSubcell P}

/-- The exact geometric producer still required from the affine square:
every normal coordinate occurring in the subcell can be mixed with every
tangent coordinate occurring in the same subcell. -/
def HasAlignedCoordinateRectangularMixing
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) : Prop :=
  ∀ a t, a ∈ alignedNormalWindow P → t ∈ alignedTangentWindow P →
    (a, t) ∈ alignedCoordinateSubcell P

private theorem affineSheetForward_eq_of_global_fst_eq
    {z w : Plane}
    (h : (affineSheetGlobalProductCoordinate z).1 =
      (affineSheetGlobalProductCoordinate w).1) :
    affineSheetPlaneForward z = affineSheetPlaneForward w := by
  unfold affineSheetGlobalProductCoordinate at h
  unfold affineSheetPlaneForward affineSheetForward
  exact congrArg scalarToLine h

private theorem rankSelectedChart_fst_eq_of_global_fst_eq
    (x : Plane) {z w : Plane}
    (h : (affineSheetGlobalProductCoordinate z).1 =
      (affineSheetGlobalProductCoordinate w).1) :
    (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x z).1 =
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x w).1 := by
  rw [rankSelectedOrthogonalProductChart_fst,
    rankSelectedOrthogonalProductChart_fst]
  exact congrArg (derivativeRangeProjection
    (fderiv ℝ affineSheetPlaneForward x))
    (affineSheetForward_eq_of_global_fst_eq h)

private theorem sub_mem_affineSheet_normalSpace_of_global_snd_eq
    (x : Plane) {z w : Plane}
    (h : (affineSheetGlobalProductCoordinate z).2 =
      (affineSheetGlobalProductCoordinate w).2) :
    z - w ∈ submersionNormalSpace affineSheetPlaneForward x := by
  rw [affineSheet_normalSpace_eq_vertical]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(planeToPair (z - w)).2, ?_⟩
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · have hfirst : (planeToPair (z - w)).1 = 0 := by
      rw [← planeToPairLinear_apply, map_sub, planeToPairLinear_apply,
        planeToPairLinear_apply]
      change (planeToPair z).1 - (planeToPair w).1 = 0
      exact sub_eq_zero.mpr h
    simpa [planeToPair] using hfirst.symm
  · simp [planeToPair]

private theorem rankSelectedChart_snd_eq_of_global_snd_eq
    (x : Plane) {z w : Plane}
    (h : (affineSheetGlobalProductCoordinate z).2 =
      (affineSheetGlobalProductCoordinate w).2) :
    (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x z).2 =
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        x w).2 := by
  rw [rankSelectedOrthogonalProductChart_snd,
    rankSelectedOrthogonalProductChart_snd]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  rw [ker_fderiv_derivativeRangeResidual_eq affineSheetPlaneForward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))]
  have hnormal := sub_mem_affineSheet_normalSpace_of_global_snd_eq x h
  unfold submersionNormalSpace canonicalNormalSpace at hnormal
  simpa only [sub_sub_sub_cancel_right] using hnormal

/-- Positivity retained by `P` puts its literal anchored centre in the same
physical square. -/
theorem AffineAlignedFirstNormalTubeCell.center_mem_cell
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    (P.R.A.allocation.anchored.center 0 : Plane) ∈ P.cell := by
  change affineSheetGlobalProductCoordinate
      (P.R.A.allocation.anchored.center 0 : Plane) ∈
    affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius
  simp only [affineCoordinateSquare, mem_prod, mem_Ioo]
  constructor <;> constructor <;> linarith [P.window.criterion.square_radius_pos]

/-- The base normal coordinate belongs to the literal normal projection.
This uses the same centre and coordinate subcell, not a proxy window. -/
theorem AffineAlignedFirstNormalTubeCell.base_mem_alignedNormalWindow
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    derivativeRangeProjection
        (fderiv ℝ affineSheetNSRSSkeleton.forward
          (P.R.A.allocation.anchored.center 0 : Plane))
        (affineSheetNSRSSkeleton.forward
          (P.R.A.allocation.anchored.center 0 : Plane)) ∈
      alignedNormalWindow P := by
  let x : Plane := P.R.A.allocation.anchored.center 0
  let chart := rankSelectedOrthogonalProductChart affineSheetNSRSSkeleton.forward
    (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num)) x
  refine ⟨(chart x).2, ?_⟩
  rw [alignedCoordinateSubcell,
    canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image]
  refine ⟨x, ?_, ?_⟩
  · exact AffineAlignedFirstNormalTubeCell.center_mem_cell P
  · apply Prod.ext
    · exact rankSelectedOrthogonalProductChart_fst _ _ _ _
    · rfl

/-- The affine global-coordinate square is closed under cross-mixing the
normal coordinate of one of its selected-chart points with the tangent
coordinate of another.  The mixed ambient point is assembled in the literal
global coordinate: its first coordinate is taken from the normal witness and
its second coordinate from the tangent witness.  The two formula lemmas above
then identify those axes with the selected rank-chart components. -/
theorem AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    HasAlignedCoordinateRectangularMixing P := by
  intro a t ha ht
  rcases ha with ⟨ta, hata⟩
  rcases ht with ⟨an, hant⟩
  rw [alignedCoordinateSubcell,
    canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image] at hata hant ⊢
  rcases hata with ⟨za, hza, hchartA⟩
  rcases hant with ⟨zt, hzt, hchartT⟩
  let u : ℝ × ℝ := ((affineSheetGlobalProductCoordinate za).1,
    (affineSheetGlobalProductCoordinate zt).2)
  let z : Plane := affineSheetGlobalProductCoordinateInv u
  have hzglobal : affineSheetGlobalProductCoordinate z = u := by
    exact affineSheetGlobalProductCoordinate_right_inv u
  have hzcell : z ∈ P.cell := by
    change affineSheetGlobalProductCoordinate z ∈ affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius
    rw [hzglobal]
    change affineSheetGlobalProductCoordinate za ∈ affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius at hza
    change affineSheetGlobalProductCoordinate zt ∈ affineCoordinateSquare
      (affineSheetGlobalProductCoordinate
        (P.R.A.allocation.anchored.center 0 : Plane)) P.squareRadius at hzt
    exact ⟨hza.1, hzt.2⟩
  refine ⟨z, hzcell, ?_⟩
  apply Prod.ext
  · calc
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z).1 =
          (rankSelectedOrthogonalProductChart affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane) za).1 :=
        rankSelectedChart_fst_eq_of_global_fst_eq _ (by
          rw [hzglobal])
      _ = a := congrArg Prod.fst hchartA
  · calc
      (rankSelectedOrthogonalProductChart affineSheetPlaneForward
        (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
        (P.R.A.allocation.anchored.center 0 : Plane) z).2 =
          (rankSelectedOrthogonalProductChart affineSheetPlaneForward
            (affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le (by norm_num))
            (P.R.A.allocation.anchored.center 0 : Plane) zt).2 :=
        rankSelectedChart_snd_eq_of_global_snd_eq _ (by
          rw [hzglobal])
      _ = t := congrArg Prod.snd hchartT

/-- Rectangular mixing closes the cylindrical-domain interface on the exact
stored square. -/
def AffineAlignedFirstNormalTubeCell.isCylindricalNormalDomain_of_mixing
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (hmix : HasAlignedCoordinateRectangularMixing P) :
    IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) P.cell
      (alignedNormalWindow P) := by
  refine ⟨alignedTangentWindow P,
    AffineAlignedFirstNormalTubeCell.base_mem_alignedNormalWindow P, ?_⟩
  intro a t
  constructor
  · intro hat
    exact ⟨⟨t, hat⟩, ⟨a, hat⟩⟩
  · rintro ⟨ha, ht⟩
    exact hmix a t ha ht

/-- The literal aligned affine square is a cylinder in its literal selected
rank chart.  All fields are supplied by the cross-mixing theorem above. -/
noncomputable def AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) P.cell
      (alignedNormalWindow P) :=
  AffineAlignedFirstNormalTubeCell.isCylindricalNormalDomain_of_mixing P
    (AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing P)

/-- Conversely, a cylinder certificate using the literal projected normal
window forces rectangular mixing.  Together with the previous theorem this
makes the remaining producer an exact obstruction rather than an informal
request for more geometry. -/
theorem AffineAlignedFirstNormalTubeCell.mixing_of_isCylindricalNormalDomain
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape)
    (hcylinder : IsCylindricalNormalDomain affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      (P.R.A.allocation.anchored.center 0 : Plane) P.cell
      (alignedNormalWindow P)) :
    HasAlignedCoordinateRectangularMixing P := by
  intro a t ha ht
  rcases ht with ⟨a', ha't⟩
  have htangent : t ∈ hcylinder.tangentDomain :=
    (hcylinder.mem_iff a' t).mp ha't |>.2
  exact (hcylinder.mem_iff a t).mpr ⟨ha, htangent⟩

/-- Exact typed boundary: for the same physical square, centre, selected
coordinate and canonical coordinate subcell, cylinder saturation is
equivalent to closure under mixing its two coordinate projections. -/
theorem AffineAlignedFirstNormalTubeCell.cylinder_iff_rectangularMixing
    {q : ℕ}
    {hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership}
    (P : AffineAlignedFirstNormalTubeCell q hnonescape) :
    Nonempty (IsCylindricalNormalDomain affineSheetNSRSSkeleton
        affineSheetNSRSSkeleton_hasCleanStratumCompatibility
        (P.R.A.allocation.anchored.center 0 : Plane) P.cell
        (alignedNormalWindow P)) ↔
      HasAlignedCoordinateRectangularMixing P := by
  constructor
  · rintro ⟨h⟩
    exact AffineAlignedFirstNormalTubeCell.mixing_of_isCylindricalNormalDomain P h
  · intro h
    exact ⟨AffineAlignedFirstNormalTubeCell.isCylindricalNormalDomain_of_mixing P h⟩

end
end VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924

#print axioms VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.center_mem_cell
#print axioms VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.hasAlignedCoordinateRectangularMixing
#print axioms VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.cylindricalNormalDomain
#print axioms VPSP.G2_2AffineAlignedFirstCylinderSaturation20260924.AffineAlignedFirstNormalTubeCell.cylinder_iff_rectangularMixing
