import Research.NoiseSelectedRectification.R2SublevelEvidenceLowerPower
import Research.NoiseSelectedRectification.P2NSRSInverseResidualUpper

/-!
# Local inverse rectangles inside actual residual sublevels

This atom separates two obligations that must both be discharged before a
sublevel power law can be claimed: a clean local inverse rectangle supplies
the geometric inclusion, while a separate measure estimate must supply its
mass.  No global coverage or allocation assertion is made here.
-/

namespace VPSP.R2LocalRectangleSublevel

open Filter Topology MeasureTheory Set Metric
open VPSP.P2SublevelEvidencePowerLaw
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSInverseResidualUpper

noncomputable section

/-- A measured subset of a residual sublevel gives a lower bound for the
actual sublevel mass. -/
theorem lower_sublevelMass_of_subset
    {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsFiniteMeasure mu]
    (rho : Omega -> Real) (S : Set Omega) {t c : Real}
    (hS : S ⊆ {z | rho z <= t})
    (hmass : c <= mu.real S) :
    c <= sublevelMass mu rho t := by
  apply hmass.trans
  change mu.real S <= mu.real {z | rho z <= t}
  exact ENNReal.toReal_mono (measure_ne_top mu {z | rho z <= t}) (measure_mono hS)

/-- A scale-indexed local mass lower bound transfers to a residual sublevel
lower bound once every local set is known to lie in that sublevel. -/
theorem lower_sublevelMass_of_local_mass
    {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega) [IsFiniteMeasure mu]
    (rho : Omega -> Real) (S : Real -> Set Omega) {a c : Real} {q : Nat}
    (hinside : forall epsilon, 0 < epsilon -> S epsilon ⊆ {z | rho z <= a * epsilon})
    (hmass : forall epsilon, 0 < epsilon -> c * epsilon ^ q <= mu.real (S epsilon)) :
    forall epsilon, 0 < epsilon ->
      c * epsilon ^ q <= sublevelMass mu rho (a * epsilon) := by
  intro epsilon hepsilon
  exact lower_sublevelMass_of_subset mu rho (S epsilon) (hinside epsilon hepsilon)
    (hmass epsilon hepsilon)

/-- Clean local geometry puts the moving normal slab inside the literal
residual sublevel of radius `L * epsilon`.  The tangent directions remain in
the fixed inverse-chart ball; this is a local inclusion only. -/
theorem exists_inverseNormalSlab_subset_residualSublevel
    {d m : Nat} {iota : Type*} [Countable iota]
    (data : NSRSFibreSkeleton d m iota)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : iota) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    exists r : Real, 0 < r /\ exists L : NNReal, forall epsilon : Real, 0 < epsilon ->
      let hf : ContDiff Real 1 data.forward := hclean.1.of_le (by norm_num)
      let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x
      let p0 := euclideanRankSelectedProductCoordinate data.forward hf x x
      Xi '' {p | p ∈ closedBall p0 r /\ norm (p.fst - p0.fst) <= epsilon} ⊆
        {z | norm (data.residual z) <= (L : Real) * epsilon} := by
  obtain ⟨r, hr, L, hL⟩ :=
    exists_pos_radius_inverseResidual_le_normal data hclean howner alpha hx
  refine ⟨r, hr, L, ?_⟩
  intro epsilon hepsilon
  dsimp
  have hfst : (euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x).fst =
      derivativeRangeProjection (fderiv Real data.forward x) data.target := by
    change derivativeRangeProjection (fderiv Real data.forward x) (data.forward x) = _
    rw [forward_eq_target_of_mem_stratum data alpha hx]
  rintro z ⟨p, hp, rfl⟩
  have hbound := hL p hp.1
  rw [← hfst] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hp.2 L.coe_nonneg)

end
end VPSP.R2LocalRectangleSublevel

#print axioms VPSP.R2LocalRectangleSublevel.lower_sublevelMass_of_subset
#print axioms VPSP.R2LocalRectangleSublevel.lower_sublevelMass_of_local_mass
#print axioms VPSP.R2LocalRectangleSublevel.exists_inverseNormalSlab_subset_residualSublevel
