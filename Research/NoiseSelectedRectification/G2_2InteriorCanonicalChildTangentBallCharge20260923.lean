import Research.NoiseSelectedRectification.G2_2ActualSliceTangentBallOccupancy20260923
import Research.NoiseSelectedRectification.G2_2FixedRankLocalizedPositiveArea20260923
import Research.NoiseSelectedRectification.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

/-!
# Interior canonical-child tangent-ball charge certificate

If a *particular* canonical allocated child contains an ambient neighbourhood
of an owned zero-fibre anchor, local inverse-chart regularity produces a
positive-radius actual tangent ball inside that same child.  Together with a
literal density floor and an exact area formula this gives a positive lower
bound for that child's canonical slice charge.

The interior premise is deliberately explicit.  Least-index/disjointified
canonical allocations are Borel cells and need not contain a neighbourhood of
any assigned anchor; the NSR-S allocation API does not currently supply it.
-/

namespace VPSP.G2_2InteriorCanonicalChildTangentBallCharge20260923

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal
open VPSP.P1RectangularNormalGram VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSCanonicalSliceCharge VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualInverseTangentJacobian
open VPSP.G2_2ActualSliceTangentBallOccupancy20260923
open VPSP.G2_2FixedRankLocalizedPositiveArea20260923
open VPSP.P2NSRSCanonicalSliceChargeAreaLowerBound20260921

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- An ambient-interior canonical child at an owned anchor captures one actual
positive-radius tangent ball.  If the child has a positive literal `G_q`
floor on its zero slice and the tangent-ball area formula has a positive
normal-Gram floor, that very child has positive canonical slice charge.

The conclusion is conditional on `hinterior`; it is not an assertion that a
canonical allocation can be refined to have this property. -/
theorem exists_interiorCanonicalChild_tangentBall_positive_sliceCharge
    (q : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (stratumDim : ι → ℕ)
    (alpha : ι) (x : data.zeroFibre)
    (hx : (x : NSRSAmbient d) ∈ data.stratum alpha) (k : ℕ)
    (hinterior : nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∈
      𝓝 (x : NSRSAmbient d))
    (cG cN : ℝ≥0∞) (hcG : 0 < cG) (hcN : 0 < cN)
    (hGfloor : ∀ z ∈
      (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩ data.zeroFibre),
      cG ≤ ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z))
    (hmeas : Measurable (fun t => ENNReal.ofReal
      (normalGramFactor (actualTangentMap data hclean (x : NSRSAmbient d)
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
          (x : NSRSAmbient d)).fst, t)))))
    (hNfloor : ∀ ρ : ℝ, 0 < ρ → ∀ t ∈ Metric.ball
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
        (x : NSRSAmbient d)).snd ρ,
      cN ≤ ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean
        (x : NSRSAmbient d)
        ((euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
          (x : NSRSAmbient d)).fst, t))))
    (harea : ∀ ρ : ℝ, 0 < ρ →
      Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (fderiv ℝ
          (derivativeRangeResidual data.forward (x : NSRSAmbient d))
          (x : NSRSAmbient d)).toLinearMap.ker)
        (actualZeroSlice data hclean (x : NSRSAmbient d) '' Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
            (x : NSRSAmbient d)).snd ρ) =
        ∫⁻ t in Metric.ball
          (euclideanRankSelectedProductCoordinate data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
            (x : NSRSAmbient d)).snd ρ,
          ENNReal.ofReal (normalGramFactor (actualTangentMap data hclean
            (x : NSRSAmbient d)
            ((euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
              (x : NSRSAmbient d)).fst, t))) ∂
            Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (fderiv ℝ
                (derivativeRangeResidual data.forward (x : NSRSAmbient d))
                (x : NSRSAmbient d)).toLinearMap.ker))
    (hdim : stratumDim (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne k) =
      Module.finrank ℝ (fderiv ℝ
        (derivativeRangeResidual data.forward (x : NSRSAmbient d))
        (x : NSRSAmbient d)).toLinearMap.ker) :
    ∃ ρ : ℝ, 0 < ρ ∧
      let B := actualZeroSlice data hclean (x : NSRSAmbient d) '' Metric.ball
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
          (x : NSRSAmbient d)).snd ρ
      cG * Measure.euclideanHausdorffMeasure
        (Module.finrank ℝ (fderiv ℝ
          (derivativeRangeResidual data.forward (x : NSRSAmbient d))
          (x : NSRSAmbient d)).toLinearMap.ker) B ≤
          sliceCharge q data hclean howner hnonescape hne stratumDim k ∧
      0 < sliceCharge q data hclean howner hnonescape hne stratumDim k := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hinterior
  obtain ⟨ρ, hρ, hinside⟩ :=
    exists_actualSlice_tangentBall_inside_ambientBall_zeroFibre
      data hclean howner alpha hx ε hε
  refine ⟨ρ, hρ, ?_⟩
  let n := Module.finrank ℝ (fderiv ℝ
    (derivativeRangeResidual data.forward (x : NSRSAmbient d))
    (x : NSRSAmbient d)).toLinearMap.ker
  let B := actualZeroSlice data hclean (x : NSRSAmbient d) '' Metric.ball
    (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      (x : NSRSAmbient d)).snd ρ
  have hBchildzero : B ⊆
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k ∩ data.zeroFibre := by
    rintro z ⟨t, ht, rfl⟩
    have hz := hinside ht
    exact ⟨hball hz.1, hz.2⟩
  have hBslice : B ⊆ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne k := by
    intro z hz
    rw [← nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum
      data hclean howner hnonescape hne k]
    exact hBchildzero hz
  have hBareaPos : 0 < Measure.euclideanHausdorffMeasure n B := by
    exact positive_actualZeroSlice_area_of_tangentBall_density_floor
      data hclean (x : NSRSAmbient d) _ _ ρ cN (by rfl) hρ hcN hmeas
      (hNfloor ρ hρ) (harea ρ hρ)
  have hcharge : cG * Measure.euclideanHausdorffMeasure n B ≤
      sliceCharge q data hclean howner hnonescape hne stratumDim k := by
    exact ennreal_mul_actualSliceArea_le_sliceCharge q data hclean howner hnonescape hne
      stratumDim k n B hBslice cG (Measure.euclideanHausdorffMeasure n B)
      (fun z hz => hGfloor z (hBchildzero hz)) hdim rfl
  exact ⟨hcharge, lt_of_lt_of_le (ENNReal.mul_pos hcG.ne' (ne_of_gt hBareaPos)) hcharge⟩

/-- A Borel allocated child may own an anchor while containing no ambient
neighbourhood of it.  This elementary singleton model is the set-theoretic
obstruction to deriving `hinterior` from ownership or countable allocation. -/
theorem no_positive_ball_subset_singleton_at_zero :
    ¬ ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℝ) r ⊆ ({0} : Set ℝ) := by
  rintro ⟨r, hr, hsub⟩
  have hhalf : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hhalfpos : 0 < r / 2 := by linarith
    simp only [sub_zero]
    rw [abs_of_pos hhalfpos]
    linarith
  have hzero : r / 2 = 0 := by
    simpa only [Set.mem_singleton_iff] using hsub hhalf
  linarith

end
end VPSP.G2_2InteriorCanonicalChildTangentBallCharge20260923

#print axioms VPSP.G2_2InteriorCanonicalChildTangentBallCharge20260923.exists_interiorCanonicalChild_tangentBall_positive_sliceCharge
