import Research.NoiseSelectedRectification.P2NSRSFiniteHeadLocalCOVGeometry
import Research.NoiseSelectedRectification.P2ActualPhysicalRectangleCoreCover

/-!
# Compact-core local product rectangles and square-COV interfaces

This is a compact-core statement, with two local conclusions selected over
the same literal stratum core.  The physical rectangles are the genuine
normal-times-tangent inverse-chart rectangles used by the local charge
argument.  Independently, the compact core has a finite canonical-source
cover with a common square-COV radius and determinant lower bound.

The theorem deliberately does not identify the physical rectangles with the
promoted allocation cells, nor does it charge an allocated cell to one of its
zero slices.  Those require an additional allocation-compatible relative
coarea statement.
-/

namespace VPSP.P2NSRSCompactCoreLocalProductRectangles

open MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSFiniteHeadLocalCOVGeometry
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualPhysicalRectangleCoreCover

noncomputable section

/-- A compact core of one literal stratum has a finite cover by actual local
normal-times-tangent rectangles.  At the same time it admits a finite
canonical-source cover with uniform local square-COV constants, and every
selected COV source carries its literal Jacobian mass identity.

The last identity is intentionally the ambient square change-of-variables
formula.  It is an interface for later work, not a Hausdorff/coarea claim or
an assertion that either finite family is compatible with the global
allocation. -/
theorem exists_compact_stratum_core_product_rectangles_with_local_COV_interface
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) :
    ∃ (R : K → Set (NSRSAmbient d)) (t : Finset K)
      (head : Finset (CanonicalSourceIndex data)) (r c : ℝ),
      0 < r ∧ 0 < c ∧
      K ⊆ canonicalSourceHeadRegion data hclean howner head ∧
      (∀ i ∈ head, IsCanonicalOwnedCOVCell data hclean i.1 i.2 r c) ∧
      (∀ i ∈ head, ∀ g : NSRSAmbient d → ℝ,
        ∫ w in localCOVCellImage data hclean (i.2 : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean (i.2 : NSRSAmbient d)) r, g w =
        ∫ z in localCOVCellSource (i.2 : NSRSAmbient d) r,
          |(localCOVCellDerivative data hclean (i.2 : NSRSAmbient d)
            (canonicalTargetToAmbient data hclean (i.2 : NSRSAmbient d)) z).det| *
            g (localCOVCellChart data hclean (i.2 : NSRSAmbient d)
              (canonicalTargetToAmbient data hclean (i.2 : NSRSAmbient d)) z)) ∧
      (∀ y, IsCompact (R y) ∧ MeasurableSet (R y) ∧
        ∃ rho > 0,
          R y =
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) y.1) ''
              (WithLp.ofLp ⁻¹'
                (Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).fst rho ×ˢ
                 Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).snd rho))) ∧
      K ⊆ ⋃ y ∈ (t : Set K), R y := by
  have hKzero : K ⊆ data.zeroFibre := by
    intro z hz
    exact sub_eq_zero.mpr (forward_eq_target_of_mem_stratum data alpha (hK hz))
  obtain ⟨head, r, c, hr, hc, hsourceCover, hcov⟩ :=
    exists_finset_canonicalSource_cover_compact_zeroFibre_with_common_COV
      data hclean howner K hcompact hKzero
  obtain ⟨R, t, hrect, hrectCover⟩ :=
    exists_finset_actualPhysicalChargeRectangles_cover_compact_stratum_core
      hclean howner prior alpha K hcompact hK
  refine ⟨R, t, head, r, c, hr, hc, hsourceCover, hcov, ?_, hrect, hrectCover⟩
  intro i hi g
  exact integralOn_localCOVCellImage_eq_integralOn_actualDerivative
    data hclean (i.2 : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean (i.2 : NSRSAmbient d)) r
    (hcov i hi).2.2.1 g

/-- A compact literal zero-core has one open ambient neighbourhood which is
simultaneously contained in the derived residual near-level set, the one
promoted allocation, and a finite union of actual local physical rectangles.
The allocation containment is obtained from the residual near-level cover;
the rectangles are retained as their compact Borel images.  This is purely a
topological/local-geometric statement and carries no mass conclusion. -/
theorem exists_open_neighborhood_compact_zeroCore_subset_nearLevel_allocation_and_rectangles
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (alpha : ι) (K : Set (NSRSAmbient d)) (hcompact : IsCompact K)
    (hK : K ⊆ data.stratum alpha) :
    ∃ (U : Set (NSRSAmbient d)) (R : K → Set (NSRSAmbient d)) (t : Finset K),
      IsOpen U ∧
      K ⊆ U ∧
      U ⊆ residualNearLevelSet data (Classical.choose hnonescape) ∧
      U ⊆ nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne ∧
      U ⊆ ⋃ y ∈ (t : Set K), R y ∧
      (∀ y, IsCompact (R y) ∧ MeasurableSet (R y) ∧
        ∃ rho > 0,
          R y =
            (euclideanRankSelectedProductCoordinateLocalInverse data.forward
              (hclean.1.of_le (by norm_num)) y.1) ''
              (WithLp.ofLp ⁻¹'
                (Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).fst rho ×ˢ
                 Metric.closedBall
                  (euclideanRankSelectedProductCoordinate data.forward
                    (hclean.1.of_le (by norm_num)) y.1 y.1).snd rho))) := by
  obtain ⟨R, t, hR, hKinterior⟩ :=
    exists_finset_actualPhysicalChargeRectangles_interior_cover_compact_stratum_core
      hclean howner prior alpha K hcompact hK
  let level := Classical.choose hnonescape
  let V : Set (NSRSAmbient d) := ⋃ y ∈ (t : Set K), R y
  let U : Set (NSRSAmbient d) := residualNearLevelSet data level ∩ interior V
  have hresidual : Continuous data.residual := by
    exact hclean.1.continuous.sub continuous_const
  have hnearOpen : IsOpen (residualNearLevelSet data level) := by
    exact isOpen_lt hresidual.norm continuous_const
  have hUopen : IsOpen U := hnearOpen.inter isOpen_interior
  have hKzero : K ⊆ data.zeroFibre := by
    intro z hz
    change data.residual z = 0
    exact sub_eq_zero.mpr (forward_eq_target_of_mem_stratum data alpha (hK hz))
  have hKnear : K ⊆ residualNearLevelSet data level := by
    intro z hz
    change ‖data.residual z‖ < level
    rw [hKzero hz]
    simpa [level] using (Classical.choose_spec hnonescape).1
  refine ⟨U, R, t, hUopen, ?_, ?_, ?_, ?_, hR⟩
  · intro z hz
    exact ⟨hKnear hz, hKinterior hz⟩
  · intro z hz
    exact hz.1
  · intro z hz
    exact residualNearLevelSet_subset_nearLevelCanonicalAllocatedRegion
      data hclean howner hnonescape hne hz.1
  · intro z hz
    exact interior_subset hz.2

end
end VPSP.P2NSRSCompactCoreLocalProductRectangles

#print axioms VPSP.P2NSRSCompactCoreLocalProductRectangles.exists_compact_stratum_core_product_rectangles_with_local_COV_interface
#print axioms VPSP.P2NSRSCompactCoreLocalProductRectangles.exists_open_neighborhood_compact_zeroCore_subset_nearLevel_allocation_and_rectangles
