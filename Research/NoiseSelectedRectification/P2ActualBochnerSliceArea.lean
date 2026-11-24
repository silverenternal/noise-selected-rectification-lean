import Research.NoiseSelectedRectification.P2ActualWeightedSliceArea
import Research.NoiseSelectedRectification.P2ActualRectangleTangentCoefficient
import Research.NoiseSelectedRectification.P2NSRSPivotNormalScale

namespace VPSP.P2ActualBochnerSliceArea

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSEuclideanProductCoordinate VPSP.P2NSRSFixedLevelSlice
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2ActualWeightedSliceArea VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2ActualRectangleTangentCoefficient VPSP.P2NSRSPivotNormalScale

noncomputable section

private theorem bochner_of_density_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (f : X → Y) (J : X → ℝ)
    (hf : AEMeasurable f mu) (hJ : AEMeasurable J mu) (hJpos : ∀ t, 0 ≤ J t)
    (hmap : Measure.map f (mu.withDensity (fun t => ENNReal.ofReal (J t))) = nu)
    (w : Y → ℝ) (hw : Measurable w) :
    (Integrable w nu ↔ Integrable (fun t => J t * w (f t)) mu) ∧
      (∫ z, w z ∂nu) = ∫ t, J t * w (f t) ∂mu := by
  have hJ' := hJ.ennreal_ofReal
  have hfinite : ∀ᵐ t ∂mu, ENNReal.ofReal (J t) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hf' := hf.mono' (withDensity_absolutelyContinuous mu (fun t => ENNReal.ofReal (J t)))
  rw [← hmap]
  constructor
  · rw [integrable_map_measure hw.aestronglyMeasurable hf',
      integrable_withDensity_iff_integrable_smul₀' hJ' hfinite]
    simp only [ENNReal.toReal_ofReal (hJpos _), smul_eq_mul, Function.comp_apply]
  · rw [integral_map hf' hw.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hJ' hfinite]
    simp only [ENNReal.toReal_ofReal (hJpos _), smul_eq_mul]

variable {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)

/-- The actual slice and its exact area density are continuous together on
a derived positive closed ball. -/
theorem exists_actualSlice_continuous_density_closedBall
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd r) ∧
      ContinuousOn (fun t => normalGramFactor (actualTangentMap data hclean x (p0.fst, t)))
        (closedBall p0.snd r) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner alpha hx
  obtain ⟨rC, hrC, hC⟩ := exists_owned_c1_inverseTangentSlice_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  obtain ⟨rJ, hrJ, _, hJ⟩ := exists_owned_continuousOn_inverseTangentSliceMetricJacobian_ball
    data hclean howner alpha hx (canonicalTargetToAmbient data hclean x)
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hC hJ
  let r := min rD (min rC rJ) / 2
  have hpos : 0 < min rD (min rC rJ) := lt_min hrD (lt_min hrC hrJ)
  have hsub : closedBall p0.snd r ⊆ ball p0.snd (min rD (min rC rJ)) :=
    closedBall_subset_ball (half_lt_self hpos)
  have hsubD : closedBall p0.snd r ⊆ ball p0.snd rD :=
    hsub.trans (ball_subset_ball (min_le_left _ _))
  have hsubC : closedBall p0.snd r ⊆ ball p0.snd rC :=
    hsub.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hsubJ : closedBall p0.snd r ⊆ ball p0.snd rJ :=
    hsub.trans (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, half_pos hpos, ?_, ?_⟩
  · have hc : ContinuousOn (inverseTangentSlice data hclean x) (closedBall p0.snd r) :=
      fun t ht => (hC t (hsubC ht)).2.continuousAt.continuousWithinAt
    exact hc.congr (fun t ht => (hD t (hsubD ht)).1)
  · exact (hJ.mono hsubJ).congr (fun t ht => (hD t (hsubD ht)).2.2)

/-- Signed area transport, with canonical tangent volume and equivalence of
the actual integrability conditions on each side. -/
theorem exists_owned_actualZeroSlice_bochner_area
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let J := fun t => normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      ∀ w : NSRSAmbient d → ℝ, Measurable w →
        (IntegrableOn w (actualZeroSlice data hclean x '' cell)
          (Measure.euclideanHausdorffMeasure n) ↔
          IntegrableOn (fun t => J t * w (actualZeroSlice data hclean x t)) cell) ∧
        (∫ z in actualZeroSlice data hclean x '' cell, w z
          ∂(Measure.euclideanHausdorffMeasure n)) =
          ∫ t in cell, J t * w (actualZeroSlice data hclean x t) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, hA⟩ := exists_owned_actualZeroSlice_weighted_area
    data hclean x howner alpha hx
  obtain ⟨rC, hrC, hfc, hJC⟩ := exists_actualSlice_continuous_density_closedBall
    data hclean x howner alpha hx
  have hsubA : closedBall p0.snd (min rA rC) ⊆ closedBall p0.snd rA :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsubC : closedBall p0.snd (min rA rC) ⊆ closedBall p0.snd rC :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨min rA rC, lt_min hrA hrC, ?_⟩
  intro cell hcell hmeas w hw
  have hmap := (hA cell (hcell.trans hsubA) hmeas).2.1
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hmap
  exact bochner_of_density_map _ _ _ _
    ((hfc.mono (hcell.trans hsubC)).aemeasurable hmeas)
    ((hJC.mono (hcell.trans hsubC)).aemeasurable hmeas)
    (fun _ => normalGramFactor_nonneg _) hmap w hw

/-- The actual prior/test weight with the live forward normal Gram. -/
def actualLiveSliceWeight {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) (psi : NSRSAmbient d → ℝ)
    (z : NSRSAmbient d) : ℝ :=
  (prior.normalizingConstant * data.gaussianWeight z) * psi z / data.normalGram z

include hclean in
theorem measurable_actualLiveSliceWeight {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (psi : NSRSAmbient d → ℝ) (hpsi : Measurable psi) :
    Measurable (actualLiveSliceWeight data prior psi) := by
  have hgram : Measurable data.normalGram := by
    unfold NSRSFibreSkeleton.normalGram
    exact measurable_normalGramFactor_rankSelectedNormalRestriction data.forward hclean.1
  exact (prior.continuous_gaussianDensity.measurable.mul hpsi).div hgram

/-- The actual rectangle tangent coefficient equals the literal physical
Hausdorff integral, for every radius below one derived positive cap. -/
theorem exists_actualTangentCoefficient_eq_hausdorff_integral
    (howner : HasLocalStratumOwnership data)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (hx : x ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ cap > 0, ∀ r : ℝ, r ≤ cap → ∀ psi : NSRSAmbient d → ℝ, Measurable psi →
      actualTangentCoefficient hclean prior x r psi =
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
            actualLiveSliceWeight data prior psi z
            ∂(Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨cap, hcap, harea⟩ := exists_owned_actualZeroSlice_bochner_area
    data hclean x howner alpha hx
  refine ⟨cap, hcap, ?_⟩
  intro r hr psi hpsi
  have hw := measurable_actualLiveSliceWeight data hclean prior psi hpsi
  have heq := (harea (closedBall p0.snd r) (closedBall_subset_closedBall hr)
    isClosed_closedBall.measurableSet (actualLiveSliceWeight data prior psi) hw).2
  change actualTangentCoefficient hclean prior x r psi = _
  rw [heq]
  dsimp only [actualTangentCoefficient]
  congr 1
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro t ht
  dsimp only [actualLiveSliceWeight, actualZeroSlice]
  ring

#print axioms exists_actualSlice_continuous_density_closedBall
#print axioms exists_owned_actualZeroSlice_bochner_area
#print axioms measurable_actualLiveSliceWeight
#print axioms exists_actualTangentCoefficient_eq_hausdorff_integral

end
end VPSP.P2ActualBochnerSliceArea
