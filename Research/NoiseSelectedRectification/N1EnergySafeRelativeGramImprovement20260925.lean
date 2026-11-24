import Research.NoiseSelectedRectification.N1EnergySafeRelativeNormalMultiplier20260925
import Research.NoiseSelectedRectification.N1RelativeNormalGramPerturbation20260925

/-!
# Energy-safe multiplier with relative Gram control

This caller replaces the absolute `M / (sigma / 4)` determinant ratio in
the energy-safe finite-noise multiplier by the relative perturbation bound
`5 ^ ambientDim`.  In particular its constant contains no power of the
operator norm of the centre derivative.
-/

namespace VPSP.N1EnergySafeRelativeGramImprovement20260925

open Filter MeasureTheory Set Metric
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSGaussianPriorCompatibility VPSP.P2LinearProductRescaling
open VPSP.P2ActualFullRectangleDCT VPSP.P2ActualWeightedRectangleDCT
open VPSP.P2ActualInverseTangentJacobian VPSP.P2ActualTangentSliceArea
open VPSP.P2NSRSEuclideanInverseRescaling VPSP.P2NSRSLocalEvidenceLower
open VPSP.P2FullRectangleRescaledDCT
open VPSP.N1GenericFiniteNoiseNormalMultiplierGate20260925
open VPSP.N1GenericStrengthenedCoordinateInjectivity20260925
open VPSP.N1GenericRelativeNormalMultiplierClosure20260925
open VPSP.N1GenericFiniteNoiseGramCaller20260925
open VPSP.N1EnergySafeGaussianComparison20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1RelativeNormalGramPerturbation20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- Energy-safe relative multiplier bound with no centre derivative-norm
power. -/
theorem hasActualRelativeNormalMultiplierBound_of_energySafeGeometry_relativeGram
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (I : Finset (Fin m)) (x : NSRSAmbient d) {r : ℝ}
    (hr : 0 ≤ r) (hxI : x ∈ normalPivotCell data.forward I)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r) :
    HasActualRelativeNormalMultiplierBound hclean prior x r
      (5 ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let A : ℝ := 5 ^ Module.finrank ℝ (NSRSAmbient d)
  let B := Real.exp 2
  dsimp only [HasActualRelativeNormalMultiplierBound]
  intro p hp
  let pz : RawCoordinate data x := (p0.fst, p.2)
  have hpz : pz ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r :=
    ⟨mem_closedBall_self hr, hp.2⟩
  obtain ⟨hqp, hlocalp, hc1p, hzp⟩ := hgeom p hp
  obtain ⟨hq0, hlocal0, hc10, hz0⟩ := hgeom pz hpz
  let z := Xi (WithLp.toLp 2 p)
  let z0 := Xi (WithLp.toLp 2 pz)
  let C := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x) z
  let C0 := fderiv ℝ (euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x) z0
  let haar : ℝ := linearProductHaarFactor
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  have hsafe := hasStrengthenedGeometry_of_energySafe hclean x hgeom
  have hJ : 0 < normalGramFactor C :=
    normalGramFactor_fderiv_euclideanRankSelectedProductCoordinate_pos
      data hclean.1 I x z hxI (hsafe p hp).2.2.2
  have hJ0 : 0 < normalGramFactor C0 :=
    normalGramFactor_fderiv_euclideanRankSelectedProductCoordinate_pos
      data hclean.1 I x z0 hxI (hsafe pz hpz).2.2.2
  have hdet : normalGramFactor C0 ≤ A * normalGramFactor C := by
    exact fullCoordinateGram_le_five_pow_mul data hclean.1 I x z z0 hxI
      (hsafe p hp).2.2.2 (hsafe pz hpz).2.2.2
  have hinv : (normalGramFactor C)⁻¹ ≤ A * (normalGramFactor C0)⁻¹ := by
    rw [← one_div, show A * (normalGramFactor C0)⁻¹ = A / normalGramFactor C0 by
      rw [div_eq_mul_inv]]
    exact (div_le_div_iff₀ hJ hJ0).2 (by simpa using hdet)
  have hweight : data.gaussianWeight z ≤ B * data.gaussianWeight z0 := by
    exact gaussianWeight_le_exp_two_mul_of_energySafeBall data x z z0
      (energySafeStrengthenedRadius_pos data hclean.1 x).le
      (energySafeStrengthenedRadius_le_one data hclean.1 x)
      (energySafeStrengthenedRadius_mul_energy_le_one data hclean.1 x) hzp hz0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hN : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  have hw : 0 ≤ data.gaussianWeight z := (Real.exp_pos _).le
  have hw0 : 0 ≤ data.gaussianWeight z0 := (Real.exp_pos _).le
  have hnormalized :
      (normalGramFactor C)⁻¹ *
          (prior.normalizingConstant * data.gaussianWeight z) ≤
        A * B * ((normalGramFactor C0)⁻¹ *
          (prior.normalizingConstant * data.gaussianWeight z0)) := by
    calc
      (normalGramFactor C)⁻¹ *
          (prior.normalizingConstant * data.gaussianWeight z) ≤
        (normalGramFactor C)⁻¹ *
          (prior.normalizingConstant * (B * data.gaussianWeight z0)) := by gcongr
      _ ≤ (A * (normalGramFactor C0)⁻¹) *
          (prior.normalizingConstant * (B * data.gaussianWeight z0)) := by gcongr
      _ = A * B * ((normalGramFactor C0)⁻¹ *
          (prior.normalizingConstant * data.gaussianWeight z0)) := by ring
  have heqp := haarFactor_mul_actualRawMultiplier_eq_forwardCoordinateDensity
    hclean prior I x p hxI hqp hlocalp hc1p (hsafe p hp).2.2.2
  have heq0 := haarFactor_mul_actualRawMultiplier_eq_forwardCoordinateDensity
    hclean prior I x pz hxI hq0 hlocal0 hc10 (hsafe pz hpz).2.2.2
  have hhaar : 0 < haar := by
    exact_mod_cast linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  have hscaled : haar * actualRawMultiplier hclean prior x p ≤
      haar * (A * B * actualRawMultiplier hclean prior x pz) := by
    rw [show haar * actualRawMultiplier hclean prior x p =
      (normalGramFactor C)⁻¹ *
        (prior.normalizingConstant * data.gaussianWeight z) by
          simpa [haar, C, z, e, Xi] using heqp]
    rw [show haar * (A * B * actualRawMultiplier hclean prior x pz) =
      A * B * (haar * actualRawMultiplier hclean prior x pz) by ring]
    rw [show haar * actualRawMultiplier hclean prior x pz =
      (normalGramFactor C0)⁻¹ *
        (prior.normalizingConstant * data.gaussianWeight z0) by
          simpa [haar, C0, z0, pz, e, Xi] using heq0]
    simpa [mul_assoc] using hnormalized
  rw [Real.norm_of_nonneg (actualRawMultiplier_nonneg hclean prior x p)]
  exact le_of_mul_le_mul_left hscaled hhaar

end

end VPSP.N1EnergySafeRelativeGramImprovement20260925

#print axioms VPSP.N1EnergySafeRelativeGramImprovement20260925.hasActualRelativeNormalMultiplierBound_of_energySafeGeometry_relativeGram
