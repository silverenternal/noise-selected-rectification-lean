import Research.NoiseSelectedRectification.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924

namespace VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
open Set Metric Topology
open VPSP.G2_2AffineSelectedGlobalCoordinateBall20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.P1CleanStratumLocalGeometry
noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

def affineCoordinateSquare (p : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  Ioo (p.1 - δ) (p.1 + δ) ×ˢ Ioo (p.2 - δ) (p.2 + δ)

private theorem coordinate_square_subset_ball (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    affineCoordinateSquare p (ε / 2) ⊆ Metric.ball p ε := by
  rintro x ⟨hx, hy⟩
  rw [Metric.mem_ball]
  change ‖x - p‖ < ε
  rw [Prod.norm_def]
  apply max_lt
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    have : |x.1 - p.1| < ε / 2 := by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    linarith
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    have : |x.2 - p.2| < ε / 2 := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    linarith

/-- Every positive ambient selected-source ball contains an explicit positive
axis-aligned global-coordinate square after applying the global coordinate.
The radius is obtained from continuity of the explicit inverse. -/
theorem exists_affineCoordinateSquare_subset_globalCoordinateBall
    (q : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧
      affineCoordinateSquare (affineSheetGlobalProductCoordinate q) δ ⊆
        affineGlobalCoordinateBall q r := by
  have hmem : affineSheetGlobalProductCoordinateInv
      (affineSheetGlobalProductCoordinate q) ∈ Metric.ball q r := by
    rw [affineSheetGlobalProductCoordinate_left_inv]
    simpa [Metric.mem_ball] using hr
  have hpre : affineSheetGlobalProductCoordinateInv ⁻¹' Metric.ball q r ∈
      𝓝 (affineSheetGlobalProductCoordinate q) :=
    continuous_affineSheetGlobalProductCoordinateInv.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hmem)
  rw [← affineGlobalCoordinateBall_eq_preimage] at hpre
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  refine ⟨ε / 2, by linarith, ?_⟩
  exact (coordinate_square_subset_ball _ hε).trans hball


/-- A fixed actual selected source contains an explicit positive global
coordinate square, and the raw frozen seed agrees with the raw coupled density
throughout that square. -/
theorem exists_affineSelected_coordinateSquare_rawFrozen
    (q : VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneStratum ()) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ affineCoordinateSquare (affineSheetGlobalProductCoordinate (q : Plane)) δ,
        affineSheetGlobalProductCoordinateInv p ∈
          (rankSelectedOrthogonalProductChart
            VPSP.G2_2AffineSheetSkeleton20260923.affineSheetPlaneForward
            (VPSP.G2_2AffineSheetSkeleton20260923.affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1.of_le
              (by norm_num)) (q : Plane)).source ∧
        VPSP.G2_2FrozenHaarGaussianDensityMatch20260923.frozenHaarPulledProductDensity
          VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductWithLpEquiv
          (VPSP.G2_2AffineRawFrozenSeedBridge20260924.affineRawFrozenSeed
            VPSP.G2_2AffineGlobalProductWithLpEquiv20260924.affineGlobalProductWithLpEquiv) p =
          VPSP.G2_2AffineCoupledNormalEnvelope20260923.affineCoupledDensity p.1 p.2 := by
  rcases VPSP.G2_2AffineSelectedSourceLocalBall20260924.exists_affineSheet_selectedSource_ball q
    with ⟨r, hr, hsource⟩
  rcases exists_affineCoordinateSquare_subset_globalCoordinateBall (q : Plane) hr
    with ⟨δ, hδ, hsquare⟩
  refine ⟨δ, hδ, ?_⟩
  intro p hp
  have hcoord := hsquare hp
  rw [affineGlobalCoordinateBall_eq_preimage] at hcoord
  constructor
  · exact hsource hcoord
  · exact VPSP.G2_2AffineGlobalFrozenRawRectangleCOV20260924.frozenGlobalSeed_eq_affineCoupledDensity p

end
end VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924
#print axioms VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924.exists_affineCoordinateSquare_subset_globalCoordinateBall
#print axioms VPSP.G2_2AffineSelectedGlobalCoordinateRectangle20260924.exists_affineSelected_coordinateSquare_rawFrozen
