import Research.NoiseSelectedRectification.N1N2CommonEnergySafeLocalGq20260927
import Research.NoiseSelectedRectification.N1CertifiedAllocationFiniteNoiseGeometry20260925

/-! The explicit N1 energy-safe factor admits a finite centre-only bound on
every energy-safe tangent rectangle, uniformly over all positive noise scales. -/

namespace VPSP.N1N2EnergySafeFiniteFactor20260927

open Set Metric MeasureTheory
open scoped ENNReal
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1EnergySafeRelativeNormalMultiplier20260925
open VPSP.N1EnergySafeIntegratedFiniteNoiseCharge20260925
open VPSP.N1CertifiedAllocationFiniteNoiseGeometry20260925
open VPSP.N1GenericFiniteNoiseIntegratedCharge20260925
open VPSP.N1N2CommonEnergySafeLocalGq20260927
open VPSP.N1N2PromotedFiniteNoiseGqCharge20260927
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.P2NSRSClosedGridTaylor VPSP.P2NSRSIntrinsicGqBudget

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

def energySafeFiniteNoiseCentreBound
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) (x : NSRSAmbient d) : ℝ≥0∞ :=
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
  let D0 := M ^ Module.finrank ℝ (NSRSAmbient d) /
    (sigma / 2) ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  ENNReal.ofReal (Crel * D0 * prior.normalizingConstant) *
    ENNReal.ofReal ((2 * Real.pi) ^ ((data.normalRank x : ℝ) / 2))

theorem energySafeFiniteNoiseCentreBound_ne_top
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu) (x : NSRSAmbient d) :
    energySafeFiniteNoiseCentreBound prior x ≠ ∞ := by
  unfold energySafeFiniteNoiseCentreBound
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem energySafeIntegratedFiniteNoiseFactor_le_centreBound
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (x : NSRSAmbient d) {r : ℝ}
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
    (t : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (ht : t ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r) :
    energySafeIntegratedFiniteNoiseFactor hclean prior x t ≤
      energySafeFiniteNoiseCentreBound prior x := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let z := actualZeroSlice data hclean x t
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let F := fderiv ℝ data.forward z
  let n := Module.finrank ℝ (canonicalNormalSpace F)
  let N := Module.finrank ℝ (submersionNormalSpace data.forward x)
  have hr : 0 ≤ r := (dist_nonneg).trans (mem_closedBall.mp ht)
  have hp : (p0.fst, t) ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r :=
    ⟨mem_closedBall_self hr, ht⟩
  have hzball : z ∈ ball x
      (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x) := by
    simpa [z, p0, actualZeroSlice] using
      (hasStrengthenedGeometry_of_energySafe hclean x hgeom (p0.fst, t) hp).2.2.2
  have hosc := fderiv_oscillation_le_on_strengthenedRadius
    data hclean.1 x z hzball
  have hFnorm : ‖F‖ ≤ M := by
    dsimp [F, M, sigma]
    calc
      ‖fderiv ℝ data.forward z‖ ≤
          ‖fderiv ℝ data.forward z - fderiv ℝ data.forward x‖ +
            ‖fderiv ℝ data.forward x‖ := by
              simpa only [sub_add_cancel] using
                norm_add_le (fderiv ℝ data.forward z - fderiv ℝ data.forward x)
                  (fderiv ℝ data.forward x)
      _ ≤ gluedPivotDerivativeCramerScale data.forward x / 2 +
          ‖fderiv ℝ data.forward x‖ := by gcongr
      _ ≤ ‖fderiv ℝ data.forward x‖ +
          gluedPivotDerivativeCramerScale data.forward x / 2 + 1 := by linarith
  have hrestrict : ‖canonicalNormalRestriction F‖ ≤ ‖F‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
    intro v
    exact ContinuousLinearMap.le_opNorm F (v : NSRSAmbient d)
  have hM : 1 ≤ M := by
    dsimp [M, sigma]
    have hs := (gluedPivotDerivativeCramerScale_pos data.forward x).le
    linarith [norm_nonneg (fderiv ℝ data.forward x)]
  have hn : n ≤ Module.finrank ℝ (NSRSAmbient d) := by
    exact Submodule.finrank_le (canonicalNormalSpace F)
  have hpow : ‖canonicalNormalRestriction F‖ ^ n ≤
      M ^ Module.finrank ℝ (NSRSAmbient d) := by
    exact (pow_le_pow_left₀ (norm_nonneg (canonicalNormalRestriction F))
      (hrestrict.trans hFnorm) n).trans (pow_le_pow_right₀ hM hn)
  have hc : 0 ≤ (sigma / 2) ^ N := by
    exact pow_nonneg (div_nonneg
      (gluedPivotDerivativeCramerScale_pos data.forward x).le (by norm_num)) _
  have hD : ‖canonicalNormalRestriction F‖ ^ n / (sigma / 2) ^ N ≤
      M ^ Module.finrank ℝ (NSRSAmbient d) / (sigma / 2) ^ N :=
    div_le_div_of_nonneg_right hpow hc
  have hprior : 0 ≤ prior.normalizingConstant := prior.normalizingConstant_pos.le
  have hCrel : 0 ≤ (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) *
      Real.exp 2 := by
    apply mul_nonneg
    · exact pow_nonneg (div_nonneg (zero_le_one.trans hM)
        (div_nonneg (gluedPivotDerivativeCramerScale_pos data.forward x).le
          (by norm_num))) _
    · exact Real.exp_nonneg _
  unfold energySafeIntegratedFiniteNoiseFactor energySafeFiniteNoiseCentreBound
  dsimp only
  gcongr

/-- The local same-cell `G_q` bound with both auxiliary coefficients
constructed: `1/c` from the live Gram floor and a finite centre-only N1
factor. Its coefficient is uniform for every positive `epsilon`. -/
theorem exists_sameCell_local_finiteNoise_le_explicitCentreGq
    (q k : ℕ) (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (stratumDim : ι → ℕ)
    (hdim : Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
        (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d)).toLinearMap.ker = k)
    (hstratumDim : stratumDim
      (nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i) = k)
    (I : Finset (Fin m))
    (hxI : (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d) ∈
      normalPivotCell data.forward I)
    {D : ℝ} (hD : 0 ≤ D)
    (hgramUpper : ∀ z ∈ nearLevelCanonicalAllocatedStratumSlice
      data hclean howner hnonescape hne i, data.normalGram z ≤ D) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r > 0, ∃ c > 0,
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      ∀ epsilon : ℝ, 0 < epsilon →
        finiteNoiseCellMass hclean prior stratumDim α x r epsilon
          (selectedZeroNormalSection data hclean howner hnonescape hne i ∩
            closedBall p0.snd r) ≤
          energySafeFiniteNoiseCentreBound prior x * ENNReal.ofReal c⁻¹ *
            ENNReal.ofReal D *
            (∫⁻ z in nearLevelCanonicalAllocatedStratumSlice
              data hclean howner hnonescape hne i,
              ENNReal.ofReal (closedGridDerivedIntrinsicGqIntegrand q data hclean.1 z)
                ∂Measure.euclideanHausdorffMeasure k) := by
  obtain ⟨r, hr, c, hc, hgeom, hlocal⟩ :=
    exists_common_energySafe_owned_principal_ball
      data hclean howner hnonescape hne i prior
  refine ⟨r, hr, c, hc, hgeom, ?_⟩
  intro epsilon hepsilon
  exact promoted_compact_normalMass_le_selected_cellGq
    q k data hclean howner hnonescape hne i prior stratumDim
    hdim hstratumDim I hxI hr.le hepsilon hgeom
    (by intro t ht; exact (hlocal t ht.2).1)
    (energySafeFiniteNoiseCentreBound prior
      (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i : NSRSAmbient d))
    (ENNReal.ofReal c⁻¹)
    (energySafeFiniteNoiseCentreBound_ne_top prior _)
    ENNReal.ofReal_ne_top
    (by
      intro t ht
      exact energySafeIntegratedFiniteNoiseFactor_le_centreBound
        hclean prior _ hgeom t ht.2)
    (by intro t ht; exact (hlocal t ht.2).2.2)
    hD hgramUpper

end
end VPSP.N1N2EnergySafeFiniteFactor20260927

#print axioms VPSP.N1N2EnergySafeFiniteFactor20260927.energySafeIntegratedFiniteNoiseFactor_le_centreBound
#print axioms VPSP.N1N2EnergySafeFiniteFactor20260927.exists_sameCell_local_finiteNoise_le_explicitCentreGq
