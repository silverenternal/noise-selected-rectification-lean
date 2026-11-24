import Research.NoiseSelectedRectification.N2AffineCertifiedCellActualLimit20260927
import Research.NoiseSelectedRectification.P2NSRSCountableOwnershipCover

/-! An open parent cover can disjointify to a cell supported entirely on the
zero fibre, with positive physical zero-section coefficient but zero actual
positive-noise likelihood. This audits the topological allocation fields,
not the particular canonical reciprocal-grid source. -/

namespace VPSP.N2AffineOpenCoverZeroTraceObstruction20260927

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetGaussianPrior20260923
open VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924
open VPSP.G2_2AffineExplicitRawCoordinateBridge20260924
open VPSP.G2_2AffineSelectedGlobalCoordinateBallMeasurable20260924
open VPSP.N2AffineCertifiedCellActualLimit20260927
open VPSP.P2NSRSCountableOwnershipCover

noncomputable section

def traceBand : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Set.Icc (-(1 : ℝ)) 1

def adversarialOpenWindow (n : ℕ) : Set (ℝ × ℝ) :=
  if n = 0 then traceBandᶜ else if n = 1 then Set.univ else ∅

theorem isClosed_traceBand : IsClosed traceBand :=
  isClosed_singleton.prod isClosed_Icc

theorem isOpen_adversarialOpenWindow (n : ℕ) : IsOpen (adversarialOpenWindow n) := by
  by_cases h0 : n = 0
  · simp [adversarialOpenWindow, h0, isClosed_traceBand.isOpen_compl]
  · by_cases h1 : n = 1
    · simp [adversarialOpenWindow, h1]
    · simp [adversarialOpenWindow, h0, h1]

theorem disjointified_secondWindow_eq_traceBand :
    disjointifyCover adversarialOpenWindow 1 = traceBand := by
  simp [disjointifyCover, adversarialOpenWindow, traceBand]

theorem adversarial_disjointified_covers_productPlane :
    (⋃ n, disjointifyCover adversarialOpenWindow n) = Set.univ := by
  rw [iUnion_disjointifyCover_eq]
  apply Set.eq_univ_of_forall
  intro p
  exact Set.mem_iUnion.2 ⟨1, by simp [adversarialOpenWindow]⟩

theorem productVolume_traceBand_eq_zero :
    ((volume : Measure ℝ).prod volume) traceBand = 0 := by
  rw [traceBand, Measure.prod_prod]
  simp

def physicalTraceBand : Set (NSRSAmbient 2) :=
  affineSheetGlobalProductCoordinate ⁻¹' traceBand

theorem measurableSet_physicalTraceBand : MeasurableSet physicalTraceBand :=
  isClosed_traceBand.measurableSet.preimage
    continuous_affineSheetGlobalProductCoordinate.measurable

/-- The actual likelihood on the second disjointified physical cell is zero
at every positive noise parameter, since that cell lies on a planar null
line. -/
theorem affine_actualTraceBand_likelihood_eq_zero
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ z in physicalTraceBand,
      residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
        ∂affineSheetStandardGaussianPrior) = 0 := by
  rw [affine_actualCell_eq_commonLebesgueProduct physicalTraceBand
    measurableSet_physicalTraceBand hepsilon]
  have hpre : affineSheetGlobalProductCoordinateInv ⁻¹' physicalTraceBand =
      traceBand := by
    ext p
    simp only [physicalTraceBand, Set.mem_preimage]
    rw [affineSheetGlobalProductCoordinate_right_inv]
  rw [hpre]
  exact setIntegral_measure_zero _ productVolume_traceBand_eq_zero

/-- The same cell has a strictly positive normalized Gaussian tangent
charge on its zero-normal section. -/
theorem gaussianReal_traceInterval_pos :
    0 < gaussianReal 0 1 (Set.Icc (-(1 : ℝ)) 1) := by
  rw [gaussianReal_apply 0 (by norm_num)]
  rw [setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
  have hsupp : Function.support (gaussianPDF 0 1) = (Set.univ : Set ℝ) := by
    apply Set.eq_univ_of_forall
    intro t
    change gaussianPDF 0 1 t ≠ 0
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (gaussianPDFReal_pos 0 1 t (by norm_num)))
  rw [hsupp]
  simp [Real.volume_Icc]

/-- The actual cell mass cannot converge to its positive zero-section
Gaussian coefficient. -/
theorem not_tendsto_affine_actualTraceBand_to_gaussianCharge :
    ¬ Tendsto (fun epsilon : ℝ =>
      (∫ z in physicalTraceBand,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 (gaussianReal 0 1 (Set.Icc (-(1 : ℝ)) 1)).toReal) := by
  intro h
  have hzero : Tendsto (fun epsilon : ℝ =>
      (∫ z in physicalTraceBand,
        residualGaussianLikelihood affineSheetNSRSSkeleton epsilon z
          ∂affineSheetStandardGaussianPrior) / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    rw [affine_actualTraceBand_likelihood_eq_zero hepsilon]
    simp
  have heq : (0 : ℝ) = (gaussianReal 0 1 (Set.Icc (-(1 : ℝ)) 1)).toReal :=
    tendsto_nhds_unique hzero h
  have hpos := gaussianReal_traceInterval_pos
  have hfinite : gaussianReal 0 1 (Set.Icc (-(1 : ℝ)) 1) ≠ ∞ := by
    have hle : gaussianReal 0 1 (Set.Icc (-(1 : ℝ)) 1) ≤ 1 := by
      simpa using (measure_mono (μ := gaussianReal 0 1)
        (subset_univ (Set.Icc (-(1 : ℝ)) 1)))
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hrpos := ENNReal.toReal_pos hpos.ne' hfinite
  linarith

end
end VPSP.N2AffineOpenCoverZeroTraceObstruction20260927

#print axioms VPSP.N2AffineOpenCoverZeroTraceObstruction20260927.disjointified_secondWindow_eq_traceBand
#print axioms VPSP.N2AffineOpenCoverZeroTraceObstruction20260927.adversarial_disjointified_covers_productPlane
#print axioms VPSP.N2AffineOpenCoverZeroTraceObstruction20260927.affine_actualTraceBand_likelihood_eq_zero
#print axioms VPSP.N2AffineOpenCoverZeroTraceObstruction20260927.gaussianReal_traceInterval_pos
#print axioms VPSP.N2AffineOpenCoverZeroTraceObstruction20260927.not_tendsto_affine_actualTraceBand_to_gaussianCharge
