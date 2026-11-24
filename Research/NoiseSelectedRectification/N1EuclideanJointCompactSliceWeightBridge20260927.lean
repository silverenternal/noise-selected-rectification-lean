import Research.NoiseSelectedRectification.N1NormalIntegrabilityTransport20260924
import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea

/-! One common compact Euclidean tangent cell supports both integrability of
the live physical Gaussian/normal-Gram weight and its signed fixed-slice area
identity on every Borel refinement. -/

namespace VPSP.N1EuclideanJointCompactSliceWeightBridge20260927

open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualBochnerSliceArea
open VPSP.N1NormalIntegrabilityTransport20260924
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- A continuous observable has a genuine finite signed physical slice
integral, with the live pointwise normal Gram and tangent metric Jacobian,
on every Borel refinement of one positive Euclidean compact ball. -/
theorem exists_compact_actualSlice_integrable_signed_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (x : NSRSAmbient d)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (hx : x ∈ data.stratum alpha)
    (psi : NSRSAmbient d → ℝ) (hpsi : Continuous psi) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let J := fun t => normalGramFactor
      (actualTangentMap data hclean x (p0.fst, t))
    ∃ r > 0, IsCompact (closedBall p0.snd r) ∧
      ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
        IntegrableOn (actualLiveSliceWeight data prior psi)
          (actualZeroSlice data hclean x '' cell)
          (Measure.euclideanHausdorffMeasure n) ∧
        IntegrableOn (fun t => J t *
          actualLiveSliceWeight data prior psi
            (actualZeroSlice data hclean x t)) cell ∧
        (∫ z in actualZeroSlice data hclean x '' cell,
          actualLiveSliceWeight data prior psi z
            ∂(Measure.euclideanHausdorffMeasure n)) =
          ∫ t in cell, J t *
            actualLiveSliceWeight data prior psi
              (actualZeroSlice data hclean x t) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, harea⟩ :=
    exists_owned_actualZeroSlice_bochner_area data hclean x howner alpha hx
  obtain ⟨rI, hrI, hint⟩ :=
    exists_owned_actualLiveSliceWeight_integrableOn
      data hclean x howner prior alpha hx psi hpsi
  let r := min rA rI
  have hr : 0 < r := lt_min hrA hrI
  refine ⟨r, hr, isCompact_closedBall _ _, ?_⟩
  intro cell hcell hmeas
  have hsubA : cell ⊆ closedBall p0.snd rA :=
    hcell.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hsubI : cell ⊆ closedBall p0.snd rI :=
    hcell.trans (closedBall_subset_closedBall (min_le_right _ _))
  have hw := measurable_actualLiveSliceWeight data hclean prior psi hpsi.measurable
  have h := harea cell hsubA hmeas
    (actualLiveSliceWeight data prior psi) hw
  have hi := hint cell hsubI hmeas
  exact ⟨hi, h.1.mp hi, h.2⟩

end
end VPSP.N1EuclideanJointCompactSliceWeightBridge20260927

#print axioms VPSP.N1EuclideanJointCompactSliceWeightBridge20260927.exists_compact_actualSlice_integrable_signed_area
