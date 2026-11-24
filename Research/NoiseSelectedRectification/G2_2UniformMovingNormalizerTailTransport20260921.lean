import Research.NoiseSelectedRectification.G2_2ActualTailNormalTubeComposition20260921

/-!
# Uniform actual-tail transport through a moving normalizer

The normal-tube/cylindrical-COV route yields a uniform raw-density tail bound
for the literal `actualResidualNearLevelTail`.  This final analytic layer
transports that bound through parameter-dependent posterior normalizers under
one uniform positive evidence floor.  It does not derive the floor or the
same-cell COV equality needed by the preceding geometric route.
-/

namespace VPSP.G2_2UniformMovingNormalizerTailTransport20260921

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2ActualResidualNearLevelTailBridge20260918
open VPSP.G2_2ActualTailNormalTubeComposition20260921

noncomputable section

/-- Uniform smallness of raw literal residual tails transports to uniform
smallness of normalized posterior tails when all normalizers share a positive
lower bound.  The tail set is arbitrary here; in the G2-2 normal-tube route it
is instantiated by `actualResidualNearLevelTail`. -/
theorem uniform_normalized_tail_of_uniform_raw_tail_and_normalizer_floor
    {X Parameter : Type*} [MeasurableSpace X]
    (mu : Measure X) (density posterior : Parameter → X → ℝ)
    (tail : ℕ → Set X) (normalizer : Parameter → ℝ) (z0 : ℝ)
    (hposterior : ∀ parameter x,
      posterior parameter x = density parameter x / normalizer parameter)
    (hz0 : 0 < z0)
    (hnormalizer_floor : ∀ parameter, z0 ≤ normalizer parameter)
    (hraw : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ parameter,
      (∫ x in tail N, density parameter x ∂mu) < eta) :
    ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ parameter,
      (∫ x in tail N, posterior parameter x ∂mu) < eta := by
  intro eta heta
  obtain ⟨N, hN⟩ := hraw (eta * z0) (mul_pos heta hz0)
  refine ⟨N, fun parameter => ?_⟩
  rw [show (∫ x in tail N, posterior parameter x ∂mu) =
      (∫ x in tail N, density parameter x ∂mu) / normalizer parameter by
        simp_rw [hposterior parameter]
        rw [integral_div]]
  apply (div_lt_iff₀ (lt_of_lt_of_le hz0 (hnormalizer_floor parameter))).2
  calc
    (∫ x in tail N, density parameter x ∂mu) < eta * z0 := hN parameter
    _ ≤ eta * normalizer parameter :=
      mul_le_mul_of_nonneg_left (hnormalizer_floor parameter) (le_of_lt heta)

/-- Direct G2-2 specialization: any supplied uniform raw bound on the literal
actual residual tail gives a uniform normalized-posterior tail bound.  The
previous normal-tube theorem is designed to supply `hraw`; keeping it as an
argument avoids hiding the cylinder, COV, envelope, and slice-charge geometry. -/
theorem uniform_normalized_actualResidualNearLevelTail_of_raw_bound_and_normalizer_floor
    {d m : ℕ} {ι Parameter : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (density posterior : Parameter → NSRSAmbient d → ℝ)
    (normalizer : Parameter → ℝ) (z0 : ℝ)
    (hposterior : ∀ parameter x,
      posterior parameter x = density parameter x / normalizer parameter)
    (hz0 : 0 < z0)
    (hnormalizer_floor : ∀ parameter, z0 ≤ normalizer parameter)
    (hraw : ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ parameter,
      (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
        density parameter x ∂volume) < eta) :
    ∀ eta : ℝ, 0 < eta → ∃ N : ℕ, ∀ parameter,
      (∫ x in actualResidualNearLevelTail data hclean howner hnonescape hne N,
        posterior parameter x ∂volume) < eta := by
  exact uniform_normalized_tail_of_uniform_raw_tail_and_normalizer_floor
    volume density posterior
    (actualResidualNearLevelTail data hclean howner hnonescape hne)
    normalizer z0 hposterior hz0 hnormalizer_floor hraw

end
end VPSP.G2_2UniformMovingNormalizerTailTransport20260921

#print axioms VPSP.G2_2UniformMovingNormalizerTailTransport20260921.uniform_normalized_tail_of_uniform_raw_tail_and_normalizer_floor
#print axioms VPSP.G2_2UniformMovingNormalizerTailTransport20260921.uniform_normalized_actualResidualNearLevelTail_of_raw_bound_and_normalizer_floor
