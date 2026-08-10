import Research.NoiseSelectedRectification.P1FiniteNormalGaussianMass
import Research.NoiseSelectedRectification.P2NSRSResidualCoordinateComparison

/-!
# Integrable Gaussian envelopes on normal spaces

The residual-coordinate comparison supplies a pointwise Gaussian envelope on
each finite-dimensional normal fibre.  This file closes the measure-theoretic
half of that statement: the envelope is integrable for the normal-space
Lebesgue measure, equivalently for its Euclidean Hausdorff measure.  It does
not assert a nonlinear tubular change-of-variables formula; transporting this
normal measure through an owned physical cell remains a separate N1 task.
-/

namespace VPSP.P2NSRSNormalGaussianIntegrability

open MeasureTheory
open scoped BigOperators
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSDerivedNormalScale
open VPSP.P2NSRSResidualCoordinateComparison

noncomputable section

/-- A centred Gaussian with any positive quadratic scale is integrable on an
arbitrary finite-dimensional real inner-product space.  The proof transports
the measure through an orthonormal coordinate isometry and then invokes the
already verified finite-product Gaussian calculation. -/
theorem integrable_realGaussian_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) volume := by
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  rw [← e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding]
  rw [← (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ V))).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hprofile : Integrable
      (finiteNormalGaussianProfile (fun _ : Fin (Module.finrank ℝ V) => b)) volume :=
    integrable_finiteNormalGaussianProfile (fun _ => hb)
  suffices heq : (((fun v : V => Real.exp (-b * ‖v‖ ^ 2)) ∘ e) ∘ WithLp.toLp 2) =
      finiteNormalGaussianProfile (fun _ : Fin (Module.finrank ℝ V) => b) by
    rw [heq]
    exact hprofile
  funext v
  simp only [Function.comp_apply, LinearIsometryEquiv.norm_map,
    finiteNormalGaussianProfile]
  rw [← Real.exp_sum]
  congr 1
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (v i)),
    Finset.mul_sum, Finset.sum_neg_distrib]
  simp [neg_mul]

/-- On a compact normal-coordinate head, a continuous chart or prior factor
does not destroy Gaussian integrability.  This is the exact analytic
multiplier needed after the physical inverse chart has supplied its own
continuous Jacobian; it deliberately does not pretend that such a Jacobian
or its change-of-variables identity has already been derived. -/
theorem integrableOn_realGaussian_norm_mul_continuous
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (K : Set V) (hK : IsCompact K)
    (w : V → ℝ) (hw : ContinuousOn w K) :
    IntegrableOn (fun v : V => Real.exp (-b * ‖v‖ ^ 2) * w v) K volume := by
  have henvelope : IntegrableOn (fun v : V => Real.exp (-b * ‖v‖ ^ 2)) K volume :=
    (integrable_realGaussian_norm hb).integrableOn
  simpa [mul_comm] using IntegrableOn.continuousOn_mul hw henvelope hK

/-- The normal-coordinate envelope produced by the residual comparison is
integrable with respect to the intrinsic Lebesgue measure of the normal
space.  This is an actual integrability statement, rather than merely a
pointwise majorant. -/
theorem integrable_normalScaleEnvelope_volume_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (_hx : x ∈ data.stratum alpha) :
    Integrable
      (fun u : submersionNormalSpace data.forward x =>
        Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2)) volume := by
  let b : ℝ := (derivedNormalLowerScale data x / 2) ^ 2 / 2
  have hb : 0 < b := by
    dsimp [b]
    have hsigma : 0 < derivedNormalLowerScale data x :=
      derivedNormalLowerScale_pos data x
    positivity
  convert integrable_realGaussian_norm (V := submersionNormalSpace data.forward x) hb using 1
  funext u
  congr 1
  dsimp [b]
  ring

/-- The same envelope is integrable for the Euclidean Hausdorff measure used
by the intrinsic normal-space geometry. -/
theorem integrable_normalScaleEnvelope_euclideanHausdorff_of_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (alpha : ι)
    {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    Integrable
      (fun u : submersionNormalSpace data.forward x =>
        Real.exp (-(((derivedNormalLowerScale data x / 2) * ‖u‖) ^ 2) / 2))
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ (submersionNormalSpace data.forward x))) := by
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact integrable_normalScaleEnvelope_volume_of_mem_stratum data alpha hx

end

end VPSP.P2NSRSNormalGaussianIntegrability

#print axioms VPSP.P2NSRSNormalGaussianIntegrability.integrable_realGaussian_norm
#print axioms VPSP.P2NSRSNormalGaussianIntegrability.integrableOn_realGaussian_norm_mul_continuous
#print axioms VPSP.P2NSRSNormalGaussianIntegrability.integrable_normalScaleEnvelope_volume_of_mem_stratum
#print axioms VPSP.P2NSRSNormalGaussianIntegrability.integrable_normalScaleEnvelope_euclideanHausdorff_of_mem_stratum
