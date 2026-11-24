import Research.NoiseSelectedRectification.P2ActualPhysicalIntrinsicLimit

/-!
# Local physical mass-to-intrinsic charge prelude

The global N2 allocation is a disjointification of ambient canonical sources,
so its cells need not retain their zero slices.  This atom records the
physical-to-Hausdorff charge estimate that is genuinely available before that
global redistribution: one F-derived inverse-chart rectangle at a time.
-/

namespace VPSP.P2ActualPhysicalChargePrelude

open Filter Topology MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2ActualPhysicalIntrinsicLimit
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualBochnerSliceArea

noncomputable section

/-- Every literal clean-stratum point owns an F-derived physical rectangle
whose small-noise mass is eventually bounded by a fixed multiple of its
literal Hausdorff zero-slice charge.  The factor is deliberately explicit;
the theorem is local and makes no assertion about the countable canonical
allocation. -/
theorem exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      let charge := ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z
          ∂(Measure.euclideanHausdorffMeasure n)
      0 < charge ∧ IntegrableOn (actualLiveSliceWeight data prior (fun _ => 1))
        (actualZeroSlice data hclean x '' closedBall p0.snd r)
        (Measure.euclideanHausdorffMeasure n) ∧
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ z in Xi '' (WithLp.ofLp ⁻¹'
          (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
          residualGaussianLikelihood data epsilon z ∂mu) /
            epsilon ^ data.normalRank x ≤
          (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) * (2 * charge) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  obtain ⟨r, hr, hcharge, hint, hgeometry⟩ :=
    exists_actualPhysicalRectangle_positive_intrinsic_test_limit
      hclean howner prior alpha hx
  obtain ⟨_hcompact, _hmeas, _htarget, _hagree, hlimit⟩ := hgeometry
  let charge : ℝ := ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
    actualLiveSliceWeight data prior (fun _ => 1) z
      ∂(Measure.euclideanHausdorffMeasure n)
  have hcharge_pos : 0 < charge := by
    dsimp [charge]
    exact hcharge
  let scale : ℝ := (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2)
  have hscale : 0 < scale :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  have htarget : 0 < scale * charge := mul_pos hscale hcharge_pos
  have htarget' : 0 < (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
      ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z
          ∂(Measure.euclideanHausdorffMeasure n) := by
    simpa [scale, charge] using htarget
  have htarget'' : 0 < (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
      ∫ z in actualZeroSlice data hclean x '' closedBall
        (euclideanRankSelectedProductCoordinate data.forward
          (hclean.1.of_le (by norm_num)) x x).snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z
          ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
            (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
    simpa only [p0, n, hf] using htarget'
  have hup :
      (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd r,
            actualLiveSliceWeight data prior (fun _ => 1) z
              ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) <
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd r,
            actualLiveSliceWeight data prior (fun _ => 1) z
              ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) +
        (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) *
          ∫ z in actualZeroSlice data hclean x '' closedBall
            (euclideanRankSelectedProductCoordinate data.forward
              (hclean.1.of_le (by norm_num)) x x).snd r,
            actualLiveSliceWeight data prior (fun _ => 1) z
              ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ
                (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) := by
    linarith
  refine ⟨r, hr, hcharge, hint, ?_⟩
  have hconst := hlimit (fun _ => 1) continuous_const
  filter_upwards [hconst.eventually (eventually_lt_nhds hup)] with epsilon hepsilon
  have hupper :
      (∫ z in Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
        residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank x < scale * charge + scale * charge := by
    simpa [scale, charge] using hepsilon
  have : scale * charge + scale * charge = scale * (2 * charge) := by ring
  rw [this] at hupper
  simpa [scale, charge] using hupper.le

/-- The physical charge rectangle can be exported with the same coordinate
domain witnesses used by its COV proof: compactness, Borel measurability,
chart-target containment, and agreement with the selected product chart.
This is still a local literal-stratum result and adds no allocation premise. -/
theorem exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry
    {d m : ℕ} {ι : Type*} [Countable ι]
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0,
      let C := WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)
      let charge := ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
        actualLiveSliceWeight data prior (fun _ => 1) z
          ∂(Measure.euclideanHausdorffMeasure n)
      0 < charge ∧
      IntegrableOn (actualLiveSliceWeight data prior (fun _ => 1))
        (actualZeroSlice data hclean x '' closedBall p0.snd r)
        (Measure.euclideanHausdorffMeasure n) ∧
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target ∧
      (∀ p ∈ C, Xi p =
        (euclideanRankSelectedProductChart data.forward hf x).symm p ∧
        ContDiffAt ℝ 1 Xi p) ∧
      ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
        (∫ z in Xi '' C, residualGaussianLikelihood data epsilon z ∂mu) /
            epsilon ^ data.normalRank x ≤
          (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2) * (2 * charge) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let n := Module.finrank ℝ
    (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  obtain ⟨r, hr, hcharge, hint, hgeometry⟩ :=
    exists_actualPhysicalRectangle_positive_intrinsic_test_limit
      hclean howner prior alpha hx
  obtain ⟨hcompact, hmeas, htarget, hagree, hlimit⟩ := hgeometry
  let charge : ℝ := ∫ z in actualZeroSlice data hclean x '' closedBall p0.snd r,
    actualLiveSliceWeight data prior (fun _ => 1) z
      ∂(Measure.euclideanHausdorffMeasure n)
  have hcharge_pos : 0 < charge := by
    dsimp [charge]
    exact hcharge
  let scale : ℝ := (2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2)
  have hscale : 0 < scale :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _
  have hup : scale * charge < scale * charge + scale * charge := by
    nlinarith [mul_pos hscale hcharge_pos]
  refine ⟨r, hr, hcharge, hint, hcompact, hmeas, htarget, hagree, ?_⟩
  have hconst := hlimit (fun _ => 1) continuous_const
  filter_upwards [hconst.eventually (eventually_lt_nhds hup)] with epsilon hepsilon
  have hupper :
      (∫ z in Xi '' (WithLp.ofLp ⁻¹'
        (closedBall p0.fst r ×ˢ closedBall p0.snd r)),
        residualGaussianLikelihood data epsilon z ∂mu) /
          epsilon ^ data.normalRank x < scale * charge + scale * charge := by
    simpa [scale, charge] using hepsilon
  have hfactor : scale * charge + scale * charge = scale * (2 * charge) := by ring
  rw [hfactor] at hupper
  simpa [scale, charge] using hupper.le

end
end VPSP.P2ActualPhysicalChargePrelude

#print axioms VPSP.P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge
#print axioms VPSP.P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry
