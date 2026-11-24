import Research.NoiseSelectedRectification.G2_2ActualResidualNearLevelTailBridge20260918

/-!
# G2-2 transport from canonical residual tails to the literal physical tail

The canonical envelope theorem controls the promoted allocated residual tail.
The literal near-level residual tail is only known to be a subset of it.  This
file supplies the exact monotonicity bridge: for a nonnegative integrable
posterior, decay of the canonical-tail integral implies decay of the literal
tail integral.  It avoids the unproved reverse inclusion and hence does not
silently replace the physical tail by the canonical one.
-/

namespace VPSP.G2_2ActualTailMassTransport20260919

open Filter MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G2_2ActualResidualNearLevelTailBridge20260918
open VPSP.G2_2CanonicalResidualTailShiftedSubset

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem tendsto_actualResidualNearLevelTail_mass_zero_of_canonicalResidualTail_decay
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d))
    (posterior : NSRSAmbient d → ℝ)
    (hposterior_integrable : Integrable posterior mu)
    (hposterior_nonneg : ∀ x, 0 ≤ posterior x)
    (hcanonical : Tendsto
      (fun N : ℕ => ∫ x in canonicalAllocatedResidualTail data hclean howner
        hnonescape hne N, posterior x ∂mu) atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ => ∫ x in actualResidualNearLevelTail data hclean howner
        hnonescape hne N, posterior x ∂mu) atTop (𝓝 0) := by
  apply squeeze_zero' ?_ (Filter.Eventually.of_forall (fun N => ?_)) hcanonical
  · exact Filter.Eventually.of_forall (fun N => integral_nonneg
      (fun x => hposterior_nonneg x))
  · apply integral_mono_measure
    · exact Measure.restrict_mono
        (actualResidualNearLevelTail_subset_canonicalAllocatedResidualTail
          data hclean howner hnonescape hne N) le_rfl
    · exact ae_restrict_of_ae (ae_of_all mu (fun x => hposterior_nonneg x))
    · exact hposterior_integrable.integrableOn

end
end VPSP.G2_2ActualTailMassTransport20260919

#print axioms VPSP.G2_2ActualTailMassTransport20260919.tendsto_actualResidualNearLevelTail_mass_zero_of_canonicalResidualTail_decay
