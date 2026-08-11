import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity

/-!
# Pointwise Euclidean inverse rescaling for NSR-S

The local rank-selected inverse already has a strict derivative at its
literal base coordinate.  This file turns that checked differential fact into
the rescaling limit used by the two-scale posterior calculation.  It is only
a fixed-base, fixed-direction statement: uniformity over a tangent cell and
the Gaussian domination of the resulting family remain separate N1/N2
obligations.

The proof deliberately uses Mathlib's `HasFDerivAt.lim_real`, so the limit is
not inserted as an opaque chart axiom.
-/

namespace VPSP.P2NSRSEuclideanInverseRescaling

open Filter Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- The strict inverse really returns the selected physical base point at its
selected Euclidean coordinate.  Keeping this equality named is important:
the subsequent forward-residual limit is attached to the literal `F`, not to
an abstract inverse germ. -/
theorem euclideanLocalInverse_apply_baseCoordinate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    Xi q0 = x := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  exact (hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    data.forward hf x).localInverse_apply_image

/-- Along every fixed Euclidean residual/tangent direction, the actual
rank-selected local inverse has its verified first-order rescaling limit.
The coefficient is the inverse of the *actual* Euclidean rank-selected
derivative, not a frozen identity map or a user-supplied chart derivative. -/
theorem tendsto_largeScale_euclideanLocalInverse_to_baseDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun c : ℝ => c • (Xi (q0 + c⁻¹ • v) - Xi q0)) atTop
      (𝓝 (e.symm v)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hderiv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  simpa [Xi, q0, e] using hderiv.lim_real v

/-- The same derivative statement in the small-positive-noise scaling used by
the posterior.  This is a literal reparameterisation of the preceding
Fréchet limit, proved through `HasFDerivAt.lim`; no informal substitution
`c=1/epsilon` is left in the proof boundary. -/
theorem tendsto_smallNoise_euclideanLocalInverse_to_baseDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun epsilon : ℝ =>
      epsilon⁻¹ • (Xi (q0 + epsilon • v) - Xi q0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (e.symm v)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hderiv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have hlarge : Tendsto (fun c : ℝ =>
      c • (Xi (q0 + c⁻¹ • v) - Xi q0)) atTop (𝓝 (e.symm v)) :=
    hderiv.lim_real v
  have hsmall := hlarge.comp (tendsto_inv_nhdsGT_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop)
  apply hsmall.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  change epsilon⁻¹ • (Xi (q0 + (epsilon⁻¹)⁻¹ • v) - Xi q0) =
    epsilon⁻¹ • (Xi (q0 + epsilon • v) - Xi q0)
  rw [inv_inv]

/-- The rescaled *literal forward residual* along the actual inverse chart
converges to the forward derivative applied to the verified inverse
derivative.  The subtraction is written with `data.forward` so the theorem
remains tied to the original residual map; subtracting the fixed target is
an algebraic corollary, not a replacement of the model.

This is still fixed-base and fixed-direction.  It is the analytic input that
the remaining compact-uniform Taylor lemma must promote, rather than a claim
of that uniform promotion. -/
theorem tendsto_smallNoise_forwardAlong_euclideanLocalInverse_to_linear
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ •
      (data.forward (Xi (q0 + epsilon • v)) - data.forward (Xi q0)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (fderiv ℝ data.forward x (e.symm v))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hXi0 : Xi q0 = x :=
    euclideanLocalInverse_apply_baseCoordinate data hclean x
  have hXiDeriv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have hforwardDeriv : HasFDerivAt data.forward (fderiv ℝ data.forward x) x :=
    hf.differentiable one_ne_zero x |>.hasFDerivAt
  have hcomp : HasFDerivAt (data.forward ∘ Xi)
      ((fderiv ℝ data.forward x).comp e.symm.toContinuousLinearMap) q0 := by
    have hforwardAtXi : HasFDerivAt data.forward (fderiv ℝ data.forward x) (Xi q0) := by
      simpa [hXi0] using hforwardDeriv
    exact hforwardAtXi.comp q0 hXiDeriv
  have hlarge : Tendsto (fun c : ℝ => c •
      ((data.forward ∘ Xi) (q0 + c⁻¹ • v) - (data.forward ∘ Xi) q0))
      atTop (𝓝 (fderiv ℝ data.forward x (e.symm v))) := by
    simpa [ContinuousLinearMap.comp_apply] using hcomp.lim_real v
  have hsmall := hlarge.comp (tendsto_inv_nhdsGT_zero :
    Tendsto (fun epsilon : ℝ => epsilon⁻¹)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop)
  apply hsmall.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  change epsilon⁻¹ •
      (data.forward (Xi (q0 + (epsilon⁻¹)⁻¹ • v)) - data.forward (Xi q0)) =
    epsilon⁻¹ •
      (data.forward (Xi (q0 + epsilon • v)) - data.forward (Xi q0))
  rw [inv_inv]

/-- Along a literal stratum point, the rescaled *residual* (rather than merely
the forward-map increment) has the same verified linear limit.  This is the
form needed by the posterior likelihood: the target cancels because the base
point belongs to the actual zero fibre, not because a chart-local residual was
silently substituted for `data.residual`. -/
theorem tendsto_smallNoise_residualAlong_euclideanLocalInverse_to_linear
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d) (hx : x ∈ data.stratum alpha)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun epsilon : ℝ => epsilon⁻¹ •
      data.residual (Xi (q0 + epsilon • v)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (fderiv ℝ data.forward x (e.symm v))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hXi0 : Xi q0 = x :=
    euclideanLocalInverse_apply_baseCoordinate data hclean x
  have hbase : data.forward (Xi q0) = data.target := by
    rw [hXi0]
    exact forward_eq_target_of_mem_stratum data alpha hx
  have hforward := tendsto_smallNoise_forwardAlong_euclideanLocalInverse_to_linear
    data hclean x v
  apply hforward.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
  change epsilon⁻¹ • (data.forward (Xi (q0 + epsilon • v)) - data.forward (Xi q0)) =
    epsilon⁻¹ • data.residual (Xi (q0 + epsilon • v))
  simp only [NSRSFibreSkeleton.residual, hbase]

/-- The actual inverse-chart trajectory itself returns to its literal physical
base point as positive noise vanishes. This small lemma is kept separate from
the rescaled derivative limit because continuous prior and test factors use
the unscaled physical point. -/
theorem tendsto_smallNoise_euclideanLocalInverse_to_base
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    Tendsto (fun epsilon : ℝ => Xi (q0 + epsilon • v))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 x) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hXi0 : Xi q0 = x := euclideanLocalInverse_apply_baseCoordinate data hclean x
  have hXiDeriv : HasFDerivAt Xi e.symm.toContinuousLinearMap q0 := by
    simpa [Xi, q0, e] using
      (hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
        data.forward hf x).hasFDerivAt
  have hepsilon : Tendsto (fun epsilon : ℝ => epsilon)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcoordinate : Tendsto (fun epsilon : ℝ => q0 + epsilon • v)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 q0) := by
    simpa using tendsto_const_nhds.add (hepsilon.smul_const v)
  change Tendsto (Xi ∘ fun epsilon : ℝ => q0 + epsilon • v)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 x)
  simpa [hXi0] using hXiDeriv.continuousAt.tendsto.comp hcoordinate

/-- Every continuous physical prior or bounded-Lipschitz test factor follows
the same true inverse-chart trajectory to its value on the selected fibre.
This is the numerator-side companion of the kernel limit and deliberately
does not freeze the factor at a nearby physical point. -/
theorem tendsto_smallNoise_continuousWeightAlong_euclideanLocalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (weight : NSRSAmbient d → ℝ) (hweight : ContinuousAt weight x)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    Tendsto (fun epsilon : ℝ => weight (Xi (q0 + epsilon • v)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (weight x)) := by
  exact hweight.tendsto.comp
    (tendsto_smallNoise_euclideanLocalInverse_to_base data hclean x v)

/-- The *live* Euclidean COV determinant is continuous along the same physical
inverse trajectory.  The determinant is deliberately not replaced by its
base value in the integrand; this theorem supplies exactly the pointwise
convergence needed to justify that replacement only after compact DCT has
provided domination. -/
theorem tendsto_smallNoise_liveInverseJacobianAlong_euclideanLocalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x)
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x))
    (u : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
    Tendsto (fun epsilon : ℝ =>
      |(fderiv ℝ phi (e.symm q0 + epsilon • u)).det|)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 |(fderiv ℝ phi (e.symm q0)).det|) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  have hphi_c1 : ContDiffAt ℝ 1 phi (e.symm q0) := by
    have hc1_at_image : ContDiffAt ℝ 1 Xi (e (e.symm q0)) := by
      simpa using hc1
    exact hc1_at_image.comp _ e.contDiff.contDiffAt
  have hdet_cont : ContinuousAt (fun w : NSRSAmbient d =>
      |(fderiv ℝ phi w).det|) (e.symm q0) := by
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hphi_c1.continuousAt_fderiv (by norm_num))).abs
  have hepsilon : Tendsto (fun epsilon : ℝ => epsilon)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpath : Tendsto (fun epsilon : ℝ => e.symm q0 + epsilon • u)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (e.symm q0)) := by
    simpa using tendsto_const_nhds.add (hepsilon.smul_const u)
  exact hdet_cont.tendsto.comp hpath

/-- The full pointwise local COV integrand has the correct small-noise limit
along one actual inverse-chart path: it retains the live determinant, a
continuous physical weight, and the true residual Gaussian kernel until the
limit. This is the common evidence/numerator integrand atom. It is not a DCT
theorem: compact uniform domination and the one-`G_q` noncompact tail are
still required before integrating this statement. -/
theorem tendsto_smallNoise_liveCOVIntegrandAlong_euclideanLocalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d) (hx : x ∈ data.stratum alpha)
    (hc1 : ContDiffAt ℝ 1
      (euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x)
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x))
    (weight : NSRSAmbient d → ℝ) (hweight : ContinuousAt weight x)
    (u : NSRSAmbient d) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
    Tendsto (fun epsilon : ℝ =>
      |(fderiv ℝ phi (e.symm q0 + epsilon • u)).det| *
        (weight (Xi (q0 + epsilon • (e u))) *
          Real.exp (-(‖epsilon⁻¹ • data.residual
            (Xi (q0 + epsilon • (e u)))‖ ^ 2 / 2))))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (|(fderiv ℝ phi (e.symm q0)).det| *
        (weight x * Real.exp (-(‖fderiv ℝ data.forward x u‖ ^ 2 / 2))))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  have hdet := tendsto_smallNoise_liveInverseJacobianAlong_euclideanLocalInverse
    data hclean x hc1 u
  have hweight_path := tendsto_smallNoise_continuousWeightAlong_euclideanLocalInverse
    data hclean x weight hweight (e u)
  have hres := tendsto_smallNoise_residualAlong_euclideanLocalInverse_to_linear
    data hclean alpha x hx (e u)
  have henergy : Tendsto (fun epsilon : ℝ =>
      -(‖epsilon⁻¹ • data.residual (Xi (q0 + epsilon • (e u)))‖ ^ 2 / 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (-(‖fderiv ℝ data.forward x (e.symm (e u))‖ ^ 2 / 2))) := by
    simpa only [neg_div] using ((hres.norm.pow 2).neg.div_const 2)
  have hkernel : Tendsto (fun epsilon : ℝ =>
      Real.exp (-(‖epsilon⁻¹ • data.residual
        (Xi (q0 + epsilon • (e u)))‖ ^ 2 / 2)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (Real.exp (-(‖fderiv ℝ data.forward x (e.symm (e u))‖ ^ 2 / 2)))) :=
    Real.continuous_exp.tendsto _ |>.comp henergy
  simpa [Xi, q0, e, phi] using hdet.mul (hweight_path.mul hkernel)

/-- The actual Gaussian likelihood kernel on the inverse chart converges
pointwise after normal rescaling to its derivative-linearised kernel.  The
statement retains the true residual until the last line, so it can be paired
with the live Jacobian in the later fixed-cell DCT rather than with a proxy
kernel.  Uniformity on compact tangent cells and a common `G_q` majorant are
separate N1/N2 obligations. -/
theorem tendsto_smallNoise_residualGaussianKernelAlong_euclideanLocalInverse
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d) (hx : x ∈ data.stratum alpha)
    (v : WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) :
    let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
    let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
    let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
    let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
    Tendsto (fun epsilon : ℝ =>
      Real.exp (-(‖epsilon⁻¹ • data.residual (Xi (q0 + epsilon • v))‖ ^ 2 / 2)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (Real.exp (-(‖fderiv ℝ data.forward x (e.symm v)‖ ^ 2 / 2)))) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward hf x
  have hres := tendsto_smallNoise_residualAlong_euclideanLocalInverse_to_linear
    data hclean alpha x hx v
  have henergy : Tendsto (fun epsilon : ℝ =>
      -(‖epsilon⁻¹ • data.residual (Xi (q0 + epsilon • v))‖ ^ 2 / 2))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (-(‖fderiv ℝ data.forward x (e.symm v)‖ ^ 2 / 2))) := by
    simpa only [neg_div] using ((hres.norm.pow 2).neg.div_const 2)
  exact Real.continuous_exp.tendsto _ |>.comp henergy

end

end VPSP.P2NSRSEuclideanInverseRescaling

#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_largeScale_euclideanLocalInverse_to_baseDerivative
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.euclideanLocalInverse_apply_baseCoordinate
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_euclideanLocalInverse_to_baseDerivative
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_forwardAlong_euclideanLocalInverse_to_linear
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_residualAlong_euclideanLocalInverse_to_linear
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_euclideanLocalInverse_to_base
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_continuousWeightAlong_euclideanLocalInverse
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_liveInverseJacobianAlong_euclideanLocalInverse
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_liveCOVIntegrandAlong_euclideanLocalInverse
#print axioms VPSP.P2NSRSEuclideanInverseRescaling.tendsto_smallNoise_residualGaussianKernelAlong_euclideanLocalInverse
