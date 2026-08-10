import Research.NoiseSelectedRectification.P2NSRSGaussianPriorCompatibility

/-!
# The concrete Gaussian-density NSR-S prior

`GaussianPriorCompatibility` is an interface because a posterior theorem may
also use a proved density domination.  This file supplies the literal
Gaussian-density model itself, separately exposing its sole remaining
normalisation obligation.  Thus later work cannot silently replace the
finite-dimensional integral of the displayed density by an arbitrary
probability-prior assumption.
-/

namespace VPSP.P2NSRSGaussianDensityPrior

open MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSGaussianPriorCompatibility

noncomputable section

/-- The literal ambient Gaussian-density prior with a named real constant.
It is a measure before, and independently of, the proof that a chosen
constant normalizes it in a given finite dimension. -/
def gaussianDensityPrior
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ) :
    Measure (NSRSAmbient d) :=
  volume.withDensity (fun x => ENNReal.ofReal
    (normalizingConstant * data.gaussianWeight x))

/-- The concrete density prior immediately satisfies the exact compatibility
interface as soon as its constant is positive.  This is an equality of
measures, not a normalisation claim. -/
def gaussianDensityPriorCompatibility
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ)
    (hconstant : 0 < normalizingConstant) :
    GaussianPriorCompatibility data (gaussianDensityPrior data normalizingConstant) :=
  ⟨normalizingConstant, hconstant, rfl⟩

/-- The finite-dimensional Gaussian integral is the only remaining condition
for the concrete density prior to be a probability measure.  Keeping it as
an explicit equality makes a future normalisation proof visible to the final
NSR-S theorem rather than hiding it behind an instance. -/
theorem gaussianDensityPrior_isProbability_of_univ
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (normalizingConstant : ℝ)
    (hmass : gaussianDensityPrior data normalizingConstant Set.univ = 1) :
    IsProbabilityMeasure (gaussianDensityPrior data normalizingConstant) :=
  ⟨hmass⟩

end

end VPSP.P2NSRSGaussianDensityPrior

#print axioms VPSP.P2NSRSGaussianDensityPrior.gaussianDensityPriorCompatibility
#print axioms VPSP.P2NSRSGaussianDensityPrior.gaussianDensityPrior_isProbability_of_univ
