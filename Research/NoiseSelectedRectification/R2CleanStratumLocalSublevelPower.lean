import Research.NoiseSelectedRectification.R2MovingProductSlabJointSublevel

/-!
# Local residual-sublevel power law at a clean stratum point

This is the paper-facing R2 interface.  It packages the literal nonlinear
moving-product-slab construction as a lower bound on the actual prior mass
of a residual sublevel set.  All constants are local to the selected clean
stratum point.  In particular, it neither asserts uniformity in the stratum
nor a global sublevel asymptotic.
-/

namespace VPSP.R2CleanStratumLocalSublevelPower

open MeasureTheory
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.R2MovingProductSlabJointSublevel

noncomputable section

/-- At each fixed clean stratum point, a locally compatible Gaussian prior
assigns at least normal-rank order mass to a residual sublevel whose radius is
linear in the noise scale.  This concerns the actual ambient prior measure,
not a coordinate pushforward or a formal local density. -/
theorem exists_local_residual_sublevelMass_ge_normalRank_power
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (prior : GaussianPriorCompatibility data mu)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ epsilon0 c : Real, 0 < epsilon0 ∧ 0 < c ∧ ∃ K : NNReal,
      ∀ epsilon : Real, 0 < epsilon → epsilon ≤ epsilon0 →
        c * epsilon ^ data.normalRank x ≤
          sublevelMass mu (fun z => ‖data.residual z‖) ((K : Real) * epsilon) := by
  obtain ⟨epsilon0, hepsilon0, c, hc, K, hmass⟩ :=
    exists_joint_sublevelMass_ge_noise_pow hclean howner prior alpha hx
  exact ⟨epsilon0, c, hepsilon0, hc, K, hmass⟩

end
end VPSP.R2CleanStratumLocalSublevelPower

#print axioms
  VPSP.R2CleanStratumLocalSublevelPower.exists_local_residual_sublevelMass_ge_normalRank_power
