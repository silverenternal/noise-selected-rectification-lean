import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Linear-coordinate pushforward boundary for G2-2

The `WithLp.ofLp` leg is volume preserving and transports restrictions exactly.
The preceding derivative equivalence is a general continuous linear equivalence,
not an isometry: its normal block contains the non-unit singular scales of the
frozen residual derivative.  Therefore its unweighted volume pushforward
cannot be replaced by target volume without a Jacobian factor.
-/

namespace VPSP.G2_2LinearPushforwardJacobianFalsification20260923

open MeasureTheory Set
open VPSP.P2NSRSEuclideanProductCoordinate

noncomputable section

/-- The Euclidean-product-to-raw-product map transports a restricted volume
exactly to the restriction of raw product volume to its image.  This is the
valid measure-level part of the `WithLp` coordinate identification. -/
theorem map_withLpOfLp_restrict_eq_restrict_image
    (A K : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    [FiniteDimensional ℝ K]
    (C : Set (WithLp 2 (A × K))) (hC : MeasurableSet C) :
    Measure.map (@WithLp.ofLp 2 (A × K)) (volume.restrict C) =
      volume.restrict ((@WithLp.ofLp 2 (A × K)) '' C) := by
  let e : WithLp 2 (A × K) ≃ᵐ A × K :=
    (WithLp.homeomorphProd 2 A K).toMeasurableEquiv
  have hmap : Measure.map (@WithLp.ofLp 2 (A × K)) volume = volume :=
    measurePreserving_withLpProd_ofLp A K |>.map_eq
  symm
  calc
    volume.restrict ((@WithLp.ofLp 2 (A × K)) '' C) =
        (Measure.map (@WithLp.ofLp 2 (A × K)) volume).restrict
          ((@WithLp.ofLp 2 (A × K)) '' C) := by rw [hmap]
    _ = Measure.map (@WithLp.ofLp 2 (A × K))
        (volume.restrict ((@WithLp.ofLp 2 (A × K)) ⁻¹'
          ((@WithLp.ofLp 2 (A × K)) '' C))) :=
      Measure.restrict_map e.measurable
        (e.measurableEmbedding.measurableSet_image.mpr hC)
    _ = Measure.map (@WithLp.ofLp 2 (A × K)) (volume.restrict C) := by
      have hpre : ((@WithLp.ofLp 2 (A × K)) ⁻¹'
          ((@WithLp.ofLp 2 (A × K)) '' C)) = C := by
        ext p
        constructor
        · rintro ⟨q, hq, hpq⟩
          have hpq' : p = q := WithLp.ofLp_injective (2 : ENNReal) hpq.symm
          simpa [hpq'] using hq
        · intro hp
          exact ⟨p, hp, rfl⟩
      rw [hpre]

/-- A one-dimensional linear equivalence with a non-unit scale does not map
Lebesgue volume to itself.  Thus set equality and bijectivity of the
rank-selected derivative equivalence cannot prove the unweighted
pushforward premise used by the G2-2 product bridge. -/
theorem scalar_two_map_volume_ne_volume :
    Measure.map (fun x : ℝ => 2 * x) volume ≠ volume := by
  intro h
  have hs := congrArg (fun μ : Measure ℝ => μ (Icc 0 1)) h
  rw [Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0),
    Measure.smul_apply, Real.volume_Icc] at hs
  norm_num at hs

end
end VPSP.G2_2LinearPushforwardJacobianFalsification20260923

#print axioms VPSP.G2_2LinearPushforwardJacobianFalsification20260923.map_withLpOfLp_restrict_eq_restrict_image
#print axioms VPSP.G2_2LinearPushforwardJacobianFalsification20260923.scalar_two_map_volume_ne_volume
