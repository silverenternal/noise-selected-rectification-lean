import Research.NoiseSelectedRectification.N1GenericRelativeNormalMultiplierClosure20260925
import Research.NoiseSelectedRectification.N1EnergySafeGaussianComparison20260925

/-!
# Energy-safe relative normal multiplier

The local rectangle is refined once more so that its physical image lies in
an energy-adapted ball.  The Gaussian ratio in the relative multiplier is
then bounded by `exp 2`, independently of the centre.  This removes the
spurious exponentially growing centre factor from the finite-noise chain.
-/

namespace VPSP.N1EnergySafeRelativeNormalMultiplier20260925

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
open VPSP.N1GenericClosedGridDerivativeOscillation20260925
open VPSP.N1GenericStrengthenedCoordinateInjectivity20260925
open VPSP.N1GenericRelativeNormalMultiplierClosure20260925
open VPSP.N1GenericFiniteNoiseGramCaller20260925
open VPSP.N1EnergySafeGaussianComparison20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The derivative-safe radius, additionally capped by the reciprocal centre
energy scale. -/
def energySafeStrengthenedRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℝ :=
  min (closedGridDerivativeStrengthenedUsableRadius data hC2 x / 2)
    (min 1 (‖x‖ + 1)⁻¹)

theorem energySafeStrengthenedRadius_pos
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : 0 < energySafeStrengthenedRadius data hC2 x := by
  unfold energySafeStrengthenedRadius
  exact lt_min (half_pos (closedGridDerivativeStrengthenedUsableRadius_pos data hC2 x))
    (lt_min zero_lt_one (inv_pos.mpr (by positivity)))

theorem energySafeStrengthenedRadius_le_derivativeRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    energySafeStrengthenedRadius data hC2 x ≤
      closedGridDerivativeStrengthenedUsableRadius data hC2 x :=
  (min_le_left _ _).trans (by
    linarith [closedGridDerivativeStrengthenedUsableRadius_pos data hC2 x])

theorem energySafeStrengthenedRadius_lt_derivativeRadius
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    energySafeStrengthenedRadius data hC2 x <
      closedGridDerivativeStrengthenedUsableRadius data hC2 x := by
  calc
    energySafeStrengthenedRadius data hC2 x ≤
        closedGridDerivativeStrengthenedUsableRadius data hC2 x / 2 := min_le_left _ _
    _ < closedGridDerivativeStrengthenedUsableRadius data hC2 x :=
      half_lt_self (closedGridDerivativeStrengthenedUsableRadius_pos data hC2 x)

theorem energySafeStrengthenedRadius_le_one
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : energySafeStrengthenedRadius data hC2 x ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem energySafeStrengthenedRadius_mul_energy_le_one
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    energySafeStrengthenedRadius data hC2 x * (‖x‖ + 1) ≤ 1 := by
  have hle : energySafeStrengthenedRadius data hC2 x ≤ (‖x‖ + 1)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hx : 0 < ‖x‖ + 1 := by positivity
  calc
    energySafeStrengthenedRadius data hC2 x * (‖x‖ + 1) ≤
        (‖x‖ + 1)⁻¹ * (‖x‖ + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ hx.ne'

/-- The same exact chart data as the strengthened geometry, with every
physical inverse image retained in the energy-safe ball. -/
def HasEnergySafeStrengthenedInverseRectangleGeometry
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (r : ℝ) : Prop :=
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  ∀ p : RawCoordinate data x,
    p ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r →
      WithLp.toLp 2 p ∈ chart.target ∧
      Xi =ᶠ[nhds (WithLp.toLp 2 p)] chart.symm ∧
      ContDiffAt ℝ 1 Xi (WithLp.toLp 2 p) ∧
      Xi (WithLp.toLp 2 p) ∈ closedBall x
        (energySafeStrengthenedRadius data hclean.1 x)

/-- Energy-safe geometry forgets to the existing derivative-strengthened
geometry without changing any map, point, or coordinate cell. -/
theorem hasStrengthenedGeometry_of_energySafe
    {data : NSRSFibreSkeleton d m ι}
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) {r : ℝ}
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r) :
    HasStrengthenedInverseRectangleGeometry hclean x r := by
  intro p hp
  obtain ⟨htarget, hagree, hc1, hball⟩ := hgeom p hp
  exact ⟨htarget, hagree, hc1, mem_ball.mpr <|
    (mem_closedBall.mp hball).trans_lt
      (energySafeStrengthenedRadius_lt_derivativeRadius data hclean.1 x)⟩

/-- The determinant comparison from strengthened geometry and the new
energy-safe Gaussian comparison give a centre-independent Gaussian factor. -/
theorem hasActualRelativeNormalMultiplierBound_of_energySafeGeometry
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (I : Finset (Fin m)) (x : NSRSAmbient d) {r : ℝ}
    (hr : 0 ≤ r) (hxI : x ∈ normalPivotCell data.forward I)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r) :
    let sigma := gluedPivotDerivativeCramerScale data.forward x
    let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
    HasActualRelativeNormalMultiplierBound hclean prior x r
      ((M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2) := by
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let A := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d)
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
  have hdet : normalGramFactor C0 ≤ A * normalGramFactor C :=
    fullCoordinateGram_le_explicit_ratio_mul data hclean.1 I x z z0 hxI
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
  have hA : 0 ≤ A := by
    apply pow_nonneg
    apply div_nonneg
    · dsimp [M, sigma]
      have hs := (gluedPivotDerivativeCramerScale_pos data.forward x).le
      linarith [norm_nonneg (fderiv ℝ data.forward x)]
    · exact (div_pos (gluedPivotDerivativeCramerScale_pos _ _) (by norm_num)).le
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

/-- The weighted actual rectangle can be refined into the energy-safe ball
while retaining the literal chart, germ agreement, regularity, integrability,
and weighted limit. -/
theorem exists_energySafeStrengthenedInverseRectangleGeometry_weightedLimit
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    ∃ r : ℝ, 0 < r ∧
      HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r ∧
      ∀ psi : NSRSAmbient d → ℝ, Continuous psi →
      Integrable (fun p : RawCoordinate data x =>
        (closedBall p0.snd r).indicator (fun t =>
          (actualRawMultiplier hclean prior x (p0.fst, t) *
            psi (Xi (WithLp.toLp 2 (p0.fst, t)))) *
          Real.exp (-‖fderiv ℝ (actualRawResidual data hclean x)
            (p0.fst, t) (p.1, 0)‖ ^ 2 / 2)) p.2) volume ∧
      Tendsto (fun epsilon : ℝ => ∫ p : RawCoordinate data x,
        rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
          (actualRawResidual data hclean x)
          (fun p => actualRawMultiplier hclean prior x p *
            psi (Xi (WithLp.toLp 2 p))) epsilon p)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (actualWeightedRectangleLimit hclean prior x r psi)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let chart := euclideanRankSelectedProductChart data.forward hf x
  let eta := energySafeStrengthenedRadius data hclean.1 x
  have heta : 0 < eta := energySafeStrengthenedRadius_pos data hclean.1 x
  have hXiContinuous : ContinuousAt Xi p0 :=
    (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
      data.forward hf x).continuousAt
  obtain ⟨delta, hdelta, hmap⟩ :=
    Metric.continuousAt_iff.mp hXiContinuous eta heta
  have hagree : {q | Xi q = chart.symm q} ∈ nhds p0 :=
    eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  obtain ⟨ragree, hragree, hagreeBall⟩ := Metric.mem_nhds_iff.mp hagree
  let cap := min (delta / 4) (ragree / 4)
  have hcap : 0 < cap := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr, hrcap, hbaseGeom, hlimit⟩ :=
    exists_actualRectangle_fullNormal_tangent_weighted_integrable_limit_le
      hclean howner prior alpha hx hcap
  refine ⟨r, hr, ?_, hlimit⟩
  intro p hp
  have hpDeltaClosed : WithLp.toLp 2 p ∈ closedBall p0 (delta / 2) := by
    apply mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) (by positivity)
    · exact hp.1.trans (hrcap.trans (min_le_left _ _)) |>.trans (by linarith)
    · exact hp.2.trans (hrcap.trans (min_le_left _ _)) |>.trans (by linarith)
  have hpAgreeClosed : WithLp.toLp 2 p ∈ closedBall p0 (ragree / 2) := by
    apply mem_closedBall_of_coordinate_bounds p0 (WithLp.toLp 2 p) (by positivity)
    · exact hp.1.trans (hrcap.trans (min_le_right _ _)) |>.trans (by linarith)
    · exact hp.2.trans (hrcap.trans (min_le_right _ _)) |>.trans (by linarith)
  have hpDelta : WithLp.toLp 2 p ∈ ball p0 delta :=
    mem_ball.mpr ((mem_closedBall.mp hpDeltaClosed).trans_lt (by linarith))
  have hpAgree : WithLp.toLp 2 p ∈ ball p0 ragree :=
    mem_ball.mpr ((mem_closedBall.mp hpAgreeClosed).trans_lt (by linarith))
  have hlocal : Xi =ᶠ[nhds (WithLp.toLp 2 p)] chart.symm := by
    apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpAgree)
    exact hagreeBall
  have hphysical := hmap hpDelta
  have hXiBase : Xi p0 = x := by
    simpa [Xi, p0, hf] using euclideanLocalInverse_apply_baseCoordinate data hclean x
  rw [hXiBase] at hphysical
  exact ⟨(hbaseGeom p hp).1, hlocal, (hbaseGeom p hp).2.2,
    mem_closedBall.mpr hphysical.le⟩

/-- Pointwise finite-noise domination with the centre-independent Gaussian
factor `exp 2`. -/
theorem haar_mul_norm_rescaledIntegrand_le_energySafePrincipalCharge
    {data : NSRSFibreSkeleton d m ι} {mu : Measure (NSRSAmbient d)}
    (hclean : HasCleanStratumCompatibility data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (I : Finset (Fin m)) (hxI : x ∈ normalPivotCell data.forward I)
    {r epsilon : ℝ} (hr : 0 ≤ r) (hepsilon : 0 < epsilon)
    (hgeom : HasEnergySafeStrengthenedInverseRectangleGeometry hclean x r)
    (p : RawCoordinate data x)
    (ht : p.2 ∈ closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x).snd r)
    (hzstratum : actualZeroSlice data hclean x p.2 ∈ data.stratum alpha) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward
      (hclean.1.of_le (by norm_num)) x
    let z0 := actualZeroSlice data hclean x p.2
    let sigma := gluedPivotDerivativeCramerScale data.forward x
    let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
    let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
    let F := fderiv ℝ data.forward z0
    let c := sigma / 2
    let U := ‖canonicalNormalRestriction F‖ ^
      Module.finrank ℝ (canonicalNormalSpace F)
    let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
    (linearProductHaarFactor
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)) : ℝ) *
      ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖ ≤
      Crel * (D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, p.2)) *
          (data.gaussianWeight z0 / data.normalGram z0))) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let z0 := actualZeroSlice data hclean x p.2
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let M := ‖fderiv ℝ data.forward x‖ + sigma / 2 + 1
  let Crel := (M / (sigma / 4)) ^ Module.finrank ℝ (NSRSAmbient d) * Real.exp 2
  let F := fderiv ℝ data.forward z0
  let c := sigma / 2
  let U := ‖canonicalNormalRestriction F‖ ^ Module.finrank ℝ (canonicalNormalSpace F)
  let D := U / c ^ Module.finrank ℝ (submersionNormalSpace data.forward x)
  let hold := hasStrengthenedGeometry_of_energySafe hclean x hgeom
  have hrelative : HasActualRelativeNormalMultiplierBound hclean prior x r Crel :=
    hasActualRelativeNormalMultiplierBound_of_energySafeGeometry
      hclean prior I x hr hxI hgeom
  have hCrel : 0 ≤ Crel := by
    dsimp [Crel]
    exact mul_nonneg (pow_nonneg (div_nonneg (by
      dsimp [M, sigma]
      linarith [norm_nonneg (fderiv ℝ data.forward x),
        (gluedPivotDerivativeCramerScale_pos data.forward x).le])
      ((div_pos (gluedPivotDerivativeCramerScale_pos data.forward x)
        (by norm_num)).le)) _) (Real.exp_nonneg _)
  have hpoint := norm_actual_rescaledIntegrand_le_zeroSliceMultiplier_mul_gaussian
    hclean prior alpha hx hCrel hepsilon
    (fun q hq => ⟨(hold q hq).1, (hold q hq).2.1.self_of_nhds⟩)
    hrelative p
  let pz : RawCoordinate data x := (p0.fst, p.2)
  have hpz : pz ∈ closedBall p0.fst r ×ˢ closedBall p0.snd r :=
    ⟨mem_closedBall_self hr, ht⟩
  have hgz := hold pz hpz
  have hgram :=
    haarFactor_mul_zeroSliceMultiplier_le_principalCharge_of_strengthenedRadius
      hclean prior alpha I hxI p.2 hgz.2.2.2 hzstratum hgz.1 hgz.2.1 hgz.2.2.1
  let haar : ℝ := linearProductHaarFactor
    (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))
  have hhaar : 0 ≤ haar := by
    exact_mod_cast (linearProductHaarFactor_pos
      (e.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))).le
  have hgauss : 0 ≤ Real.exp (-‖p.1‖ ^ 2 / 2) := Real.exp_nonneg _
  calc
    haar * ‖rescaledRectangleIntegrand p0.fst r (closedBall p0.snd r)
        (actualRawResidual data hclean x)
        (actualRawMultiplier hclean prior x) epsilon p‖ ≤
      haar * (Crel * actualRawMultiplier hclean prior x (p0.fst, p.2) *
        Real.exp (-‖p.1‖ ^ 2 / 2)) := mul_le_mul_of_nonneg_left hpoint hhaar
    _ = Crel * (haar * actualRawMultiplier hclean prior x (p0.fst, p.2)) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by ring
    _ ≤ Crel * (D * prior.normalizingConstant *
        (normalGramFactor (actualTangentMap data hclean x (p0.fst, p.2)) *
          (data.gaussianWeight z0 / data.normalGram z0))) *
        Real.exp (-‖p.1‖ ^ 2 / 2) := by gcongr

end

end VPSP.N1EnergySafeRelativeNormalMultiplier20260925

#print axioms VPSP.N1EnergySafeRelativeNormalMultiplier20260925.hasStrengthenedGeometry_of_energySafe
#print axioms VPSP.N1EnergySafeRelativeNormalMultiplier20260925.hasActualRelativeNormalMultiplierBound_of_energySafeGeometry
#print axioms VPSP.N1EnergySafeRelativeNormalMultiplier20260925.exists_energySafeStrengthenedInverseRectangleGeometry_weightedLimit
#print axioms VPSP.N1EnergySafeRelativeNormalMultiplier20260925.haar_mul_norm_rescaledIntegrand_le_energySafePrincipalCharge
