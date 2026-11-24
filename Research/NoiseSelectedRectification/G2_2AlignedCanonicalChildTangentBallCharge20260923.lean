import Research.NoiseSelectedRectification.G2_2FixedRankLocalSliceChargeComposition20260923
import Research.NoiseSelectedRectification.G2_2FixedRankLocalizedPositiveArea20260923

/-!
# Aligned canonical-child tangent-ball charge certificate

A local inverse-chart tangent ball supplies positive canonical slice charge
only after the *same* tangent image is explicitly aligned with one canonical
allocated child and is contained in the relative density-floor neighbourhood.
The alignment is an assumption: the canonical allocation may cut every local
neighbourhood, as recorded by the existing countermodel/audits.
-/

namespace VPSP.G2_2AlignedCanonicalChildTangentBallCharge20260923

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion VPSP.P2NSRSGlobalPhysicalCover
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface VPSP.P2NSRSCanonicalSliceCharge
open VPSP.P2NSRSClosedGridTaylor VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.G1_2RefinedSourceWindowCover20260921
open VPSP.G2_2FixedRankLocalSliceChargeComposition20260923
open VPSP.G2_2FixedRankLocalizedPositiveArea20260923

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- An aligned positive-radius actual tangent subcell gives a strictly positive
literal canonical slice charge.  The result combines the local intrinsic
`G_q` density floor with the normal-Gram area formula.  Neither alignment
with child `k`, tangent-ball occupancy in that child, nor containment in the
returned relative neighbourhood is derived from NSR-S. -/
theorem exists_alignedCanonicalChild_tangentBall_positive_sliceCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (alpha : ι) (x : data.zeroFibre)
    (hx : (x : NSRSAmbient d) ∈ data.stratum alpha)
    (commonWindow : data.zeroFibre → Set (NSRSAmbient d))
    (cell : Set (NSRSAmbient d))
    (hcell : cell ⊆ refinedSourceWindowNeighborhood data hclean howner commonWindow x) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ U : Set (NSRSAmbient d),
      U ∈ 𝓝[{z | data.normalRank z = data.normalRank (x : NSRSAmbient d)}]
        (x : NSRSAmbient d) ∧
      ∀ (k : ℕ)
        (tangentCell : Set
          ((fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
            (x : NSRSAmbient d)).toLinearMap.ker))
        (t0 : (fderiv ℝ (derivativeRangeResidual data.forward (x : NSRSAmbient d))
          (x : NSRSAmbient d)).toLinearMap.ker)
        (ρ : ℝ),
        Metric.ball t0 ρ ⊆ tangentCell → 0 < ρ →
        Measurable (fun t => ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
              (x : NSRSAmbient d)).fst, t)))) →
        (∀ t ∈ tangentCell, c ≤ ENNReal.ofReal
          (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
              (x : NSRSAmbient d)).fst, t)))) →
        actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell =
          cell ∩ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩
            data.zeroFibre →
        actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell ⊆ U →
        stratumDim (chosenStratumOfZeroFibre data x) =
          Module.finrank ℝ ((fderiv ℝ
            (derivativeRangeResidual data.forward (x : NSRSAmbient d))
            (x : NSRSAmbient d)).toLinearMap.ker) →
        Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ ((fderiv ℝ
            (derivativeRangeResidual data.forward (x : NSRSAmbient d))
            (x : NSRSAmbient d)).toLinearMap.ker))
          (actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell) =
          ∫⁻ t in tangentCell, ENNReal.ofReal
            (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
              ((euclideanRankSelectedProductCoordinate data.forward
                (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
                (x : NSRSAmbient d)).fst, t))) ∂
              (Measure.euclideanHausdorffMeasure
                (Module.finrank ℝ ((fderiv ℝ
                  (derivativeRangeResidual data.forward (x : NSRSAmbient d))
                  (x : NSRSAmbient d)).toLinearMap.ker))) →
        c * Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ ((fderiv ℝ
            (derivativeRangeResidual data.forward (x : NSRSAmbient d))
            (x : NSRSAmbient d)).toLinearMap.ker))
          (actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell) ≤
          sliceCharge q data hclean howner hnonescape hne stratumDim k ∧
        0 < sliceCharge q data hclean howner hnonescape hne stratumDim k := by
  rcases exists_fixedRankLocal_actualSliceArea_charge_lower_bound
    q data hclean howner hnonescape hne stratumDim alpha x hx commonWindow cell hcell with
    ⟨c, hc, U, hU, hcharge⟩
  refine ⟨c, hc, U, hU, ?_⟩
  intro k tangentCell t0 ρ hball hρ hmeas hfactorFloor halign hsubU hdim harea
  let n := Module.finrank ℝ ((fderiv ℝ
    (derivativeRangeResidual data.forward (x : NSRSAmbient d))
    (x : NSRSAmbient d)).toLinearMap.ker)
  let actualSlice := actualZeroSlice data hclean (x : NSRSAmbient d) '' tangentCell
  have hareaPos : 0 < Measure.euclideanHausdorffMeasure n actualSlice := by
    exact positive_actualZeroSlice_area_of_tangentBall_density_floor data hclean
      (x : NSRSAmbient d) tangentCell t0 ρ c hball hρ hc hmeas hfactorFloor harea
  have hnonempty : actualSlice.Nonempty := by
    apply nonempty_of_measure_ne_zero
    exact ne_of_gt hareaPos
  have hchargeBound : c * Measure.euclideanHausdorffMeasure n actualSlice ≤
      sliceCharge q data hclean howner hnonescape hne stratumDim k := by
    apply hcharge k n actualSlice (Measure.euclideanHausdorffMeasure n actualSlice)
    · exact halign
    · exact hsubU
    · exact hnonempty
    · exact hdim
    · rfl
  exact ⟨hchargeBound, lt_of_lt_of_le (ENNReal.mul_pos hc.ne' (ne_of_gt hareaPos)) hchargeBound⟩

end
end VPSP.G2_2AlignedCanonicalChildTangentBallCharge20260923

#print axioms VPSP.G2_2AlignedCanonicalChildTangentBallCharge20260923.exists_alignedCanonicalChild_tangentBall_positive_sliceCharge
