import Research.NoiseSelectedRectification.P2GaussianPhysicalEnvelopeObstruction
import Research.NoiseSelectedRectification.N2AffineGlobalPhysicalProductDensity20260926

/-!
# Affine physical normal-factor obstruction to a pointwise `Spec`

The affine witness has an exact common physical product density, but its
normal factor is a shrinking Gaussian divided by the noise scale.  This file
ties the general envelope obstruction to that literal affine factor.  Thus
the affine product-density theorem supplies an integrated `O(ε)` budget, not
the fixed integrable pointwise majorant required by `PhysicalMajorant.Spec`.
-/

namespace VPSP.N2AffineNormalizedPhysicalSpecObstruction20260927

open Set MeasureTheory
open scoped ENNReal
open VPSP.P2GaussianPhysicalEnvelopeObstruction

noncomputable section

/-- The normalized affine normal profile appearing in the common-frame
factorization, with the harmless fixed tangent Gaussian factor removed. -/
def affineNormalizedNormalKernel (epsilon t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t ^ 2) / epsilon ^ 2)) /
    ENNReal.ofReal epsilon

theorem no_finite_affine_normalized_normal_kernel_majorant
    {b epsilonMax : ℝ} (hb : 0 < b) (he : 0 < epsilonMax)
    (M : ℝ → ℝ≥0∞)
    (hM : AEMeasurable M (volume.restrict (Ioo 0 b)))
    (hfinite : (∫⁻ t, M t ∂volume.restrict (Ioo 0 b)) ≠ ∞) :
    ¬ (∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < epsilonMax →
      ∀ᵐ t ∂volume.restrict (Ioo 0 b),
        affineNormalizedNormalKernel (r : ℝ) t ≤ M t) := by
  intro hdom
  apply no_finite_ennreal_rational_noise_majorant hb he M hM hfinite
  intro r hr hre
  simpa [affineNormalizedNormalKernel, ENNReal.ofReal_div_of_pos hr] using
    hdom r hr hre

/-- Any one-dimensional physical `Spec` cell containing a one-sided normal
neighbourhood is impossible for the affine normalized normal factor.  This is
the exact affine specialization of the fixed-envelope obstruction; it does
not rule out integrated budgets or rescaled-normal envelopes. -/
theorem no_affine_normalized_normal_spec_cell_near_peak
    {ι : Type*} [Countable ι] {S : Set ℝ} {ownerMass : ι → ℝ≥0∞}
    (P : VPSP.P2NSRSPhysicalMajorant.Spec volume S
      (fun ε t => ENNReal.ofReal (Real.exp (-(t ^ 2) / ε ^ 2)))
      ownerMass (fun ε => ENNReal.ofReal ε))
    (i : ι) {b : ℝ} (hb : 0 < b) (hcell : Ioo 0 b ⊆ P.cell i) : False := by
  have hmeas : AEMeasurable (P.majorant i) (volume.restrict (Ioo 0 b)) :=
    (P.measurable_majorant i).mono_measure (Measure.restrict_mono hcell le_rfl)
  have hfiniteCell : (∫⁻ t, P.majorant i t ∂volume.restrict (P.cell i)) ≠ ∞ :=
    ne_top_of_le_ne_top P.summable (ENNReal.le_tsum i)
  have hfinite : (∫⁻ t, P.majorant i t ∂volume.restrict (Ioo 0 b)) ≠ ∞ :=
    ne_top_of_le_ne_top hfiniteCell
      (lintegral_mono' (Measure.restrict_mono hcell le_rfl) le_rfl)
  apply no_finite_affine_normalized_normal_kernel_majorant hb P.epsilonMax_pos
    (P.majorant i) hmeas hfinite
  intro r hr hre
  exact (P.dominates r hr hre i).filter_mono
    (ae_mono (Measure.restrict_mono hcell le_rfl))

end
end VPSP.N2AffineNormalizedPhysicalSpecObstruction20260927

#print axioms VPSP.N2AffineNormalizedPhysicalSpecObstruction20260927.no_finite_affine_normalized_normal_kernel_majorant
#print axioms VPSP.N2AffineNormalizedPhysicalSpecObstruction20260927.no_affine_normalized_normal_spec_cell_near_peak
