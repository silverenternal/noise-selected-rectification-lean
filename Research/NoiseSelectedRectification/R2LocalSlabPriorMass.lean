import Research.NoiseSelectedRectification.R2LocalRectangleSublevel
import Research.NoiseSelectedRectification.P2NSRSCanonicalComplementSuppression

/-!
# Prior mass bridge for moving local normal slabs

The local inverse-rectangle theorem supplies a geometric inclusion of a
moving normal slab into a residual sublevel.  This file isolates the separate
measure-theoretic step: a likelihood lower bound on precisely that moving
slab gives a prior-mass lower bound, since the Gaussian likelihood is at most
one.  It does not manufacture the required moving-slab likelihood estimate.
-/

namespace VPSP.R2LocalSlabPriorMass

open Filter Topology MeasureTheory Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSPromotedComplementTail
open VPSP.P2SublevelEvidencePowerLaw VPSP.R2LocalRectangleSublevel

noncomputable section

/-- A function bounded above by one has set integral at most the real mass of
the set.  The integrability assumption prevents a totalised integral from
being used as a spurious lower bound. -/
theorem setIntegral_le_measureReal_of_nonneg_le_one
    {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsFiniteMeasure mu]
    (f : Omega -> Real) (S : Set Omega) (hfin : Integrable f mu)
    (hone : forall z, f z <= 1) :
    (∫ z in S, f z ∂mu) <= mu.real S := by
  have hset : (∫ z in S, f z ∂mu) <= ∫ z in S, (1 : Real) ∂mu := by
    apply integral_mono_ae hfin.integrableOn
      ((integrable_const (μ := mu) (1 : Real)).integrableOn)
    filter_upwards with z
    exact hone z
  simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul,
    mul_one, Measure.real] using hset

/-- A lower likelihood mass on a moving local set gives the same lower bound
for its genuine prior mass. -/
theorem local_mass_lower_of_likelihood_lower
    {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsFiniteMeasure mu]
    (f : Omega -> Real) (S : Real -> Set Omega) {c epsilon : Real} {q : Nat}
    (_hepsilon : 0 < epsilon) (hfin : Integrable f mu)
    (hone : forall z, f z <= 1)
    (hlower : c * epsilon ^ q <= ∫ z in S epsilon, f z ∂mu) :
    c * epsilon ^ q <= mu.real (S epsilon) := by
  exact hlower.trans (setIntegral_le_measureReal_of_nonneg_le_one mu f (S epsilon)
    hfin hone)

/-- Combining a moving-slab likelihood lower bound with its already-proved
geometric inclusion gives the desired residual-sublevel power lower bound.
The assumptions deliberately retain the set `S`; callers must prove that it
is the literal F-derived inverse normal slab rather than a different chart
cell. -/
theorem sublevel_lower_of_local_slab_likelihood_lower
    {d m : Nat} {iota : Type*} [Countable iota]
    {data : NSRSFibreSkeleton d m iota} {mu : Measure (NSRSAmbient d)}
    [IsProbabilityMeasure mu]
    (hclean : HasCleanStratumCompatibility data)
    (S : Real -> Set (NSRSAmbient d)) {a c : Real} {q : Nat}
    (hinside : forall epsilon, 0 < epsilon ->
      S epsilon ⊆ {z | norm (data.residual z) <= a * epsilon})
    (epsilon : Real) (hepsilon : 0 < epsilon)
    (hlower : c * epsilon ^ q <=
      ∫ z in S epsilon, residualGaussianLikelihood data epsilon z ∂mu) :
    c * epsilon ^ q <=
      sublevelMass mu (fun z => norm (data.residual z)) (a * epsilon) := by
  have hfin : Integrable (residualGaussianLikelihood data epsilon) mu := by
    rw [residualGaussianLikelihood_eq_energyGapLikelihood]
    exact VPSP.P1EnergyGapPosteriorTail.integrable_energyGapLikelihood mu
      (measurable_residualEnergy data hclean) (residualEnergy_nonneg data) hepsilon
  have hmass : c * epsilon ^ q <= mu.real (S epsilon) :=
    local_mass_lower_of_likelihood_lower mu (residualGaussianLikelihood data epsilon) S
      hepsilon hfin (fun z => (residualGaussianLikelihood_nonneg_le_one data hepsilon z).2) hlower
  exact lower_sublevelMass_of_subset mu (fun z => norm (data.residual z)) (S epsilon)
    (hinside epsilon hepsilon) hmass

end
end VPSP.R2LocalSlabPriorMass

#print axioms VPSP.R2LocalSlabPriorMass.setIntegral_le_measureReal_of_nonneg_le_one
#print axioms VPSP.R2LocalSlabPriorMass.local_mass_lower_of_likelihood_lower
#print axioms VPSP.R2LocalSlabPriorMass.sublevel_lower_of_local_slab_likelihood_lower
