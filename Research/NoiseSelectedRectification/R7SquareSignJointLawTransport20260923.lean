import Research.NoiseSelectedRectification.R7PhysicalCoordinateL1MapTransport20260923

/-!
# R7 square/sign branch-joint coordinate transport

The scalar square coordinate is two-to-one away from zero.  This module
introduces the literal branch-aware coordinate map
`(x,y) ↦ (x², sign x, y)` and proves its measurability.  Its transport theorem
is deliberately conditional on the weighted pushforward certificate: the
factor `t⁻¹ᐟ²`, the two branches, and any normal-coordinate Jacobian must be
present in that certificate.  No unweighted square-map COV is asserted.
-/

namespace VPSP.R7SquareSignJointLawTransport20260923

open MeasureTheory Set
open VPSP.R7PhysicalCoordinateL1MapTransport20260923

noncomputable section

/-- The literal square/sign coordinate retaining both scalar inverse branches.
The zero branch has sign `0`; a concrete weighted coordinate law must account
for it rather than silently identifying it with either nonzero branch. -/
def squareSignJointCoordinate {Y : Type*} (z : ℝ × Y) : (ℝ × ℝ) × Y :=
  ((z.1 ^ 2, Real.sign z.1), z.2)

/-- `Real.sign` is Borel measurable, with an explicit three-piece proof. -/
theorem measurable_real_sign : Measurable (fun x : ℝ => Real.sign x) := by
  have hrepr : (fun x : ℝ => Real.sign x) =
      fun x => if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 := by
    funext x
    by_cases hn : x < 0
    · simp [hn, Real.sign_of_neg hn]
    · by_cases hp : 0 < x
      · simp [hn, hp, Real.sign_of_pos hp]
      · have hz : x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp [hz, Real.sign_zero]
  rw [hrepr]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- The branch-aware square coordinate is measurable for every measurable
auxiliary coordinate space. -/
theorem measurable_squareSignJointCoordinate {Y : Type*} [MeasurableSpace Y] :
    Measurable (@squareSignJointCoordinate Y) := by
  unfold squareSignJointCoordinate
  apply Measurable.prodMk
  · exact Measurable.prodMk
      (measurable_fst.pow measurable_const) (measurable_real_sign.comp measurable_fst)
  · exact measurable_snd

/-- The branch-aware joint coordinate law induced by a weighted physical
reference measure.  A concrete R7 proof must separately identify this
pushforward with its explicit `t^{-1/2}` two-branch density. -/
def squareSignJointLaw {Y : Type*} [MeasurableSpace Y]
    (κ : Measure (ℝ × Y)) (sourceWeight : (ℝ × Y) → ENNReal) :
    Measure ((ℝ × ℝ) × Y) :=
  Measure.map squareSignJointCoordinate (κ.withDensity sourceWeight)

/-- A certified weighted branch-joint law transports the physical `L¹`
discrepancy exactly.  In an R7 instantiation, the induced
`squareSignJointLaw` must be proved equal to the explicit coordinate law whose
density carries the `t^{-1/2}` square Jacobian, both sign branches, and any
normal-coordinate Radon--Nikodym factor. -/
theorem physical_l1_eq_squareSignJoint_coordinate_of_weighted_map
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (κ : Measure (ℝ × Y)) (sourceWeight : (ℝ × Y) → ENNReal)
    (μ : Measure X) (Ξ : ((ℝ × ℝ) × Y) → X)
    (p q : X → ℝ) (coordinateError : (ℝ × Y) → ℝ)
    (hΞ : Measurable Ξ)
    (hmap : Measure.map (Ξ ∘ squareSignJointCoordinate)
      (κ.withDensity sourceWeight) = μ)
    (hphysical_meas : AEStronglyMeasurable (fun x => ‖p x - q x‖) μ)
    (hcoordinate : (fun z => ‖p (Ξ (squareSignJointCoordinate z)) -
      q (Ξ (squareSignJointCoordinate z))‖) =ᵐ[κ.withDensity sourceWeight]
        coordinateError) :
    (∫ x, ‖p x - q x‖ ∂μ) =
      ∫ z, coordinateError z ∂(κ.withDensity sourceWeight) := by
  exact physical_l1_eq_coordinate_l1_of_weighted_map κ sourceWeight μ
    (Ξ ∘ squareSignJointCoordinate) p q coordinateError
    (hΞ.comp measurable_squareSignJointCoordinate) hmap hphysical_meas hcoordinate

/-- Once the square/sign pushforward has been identified with an explicit
branch-coordinate law, a physical coordinate map transports the discrepancy
through that law.  The two hypotheses are intentionally separate: the first
is the nonlinear square COV/Radon--Nikodym step, while the second is the
physical-coordinate transport step. -/
theorem physical_l1_eq_branchJoint_l1_of_law
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (κ : Measure (ℝ × Y)) (sourceWeight : (ℝ × Y) → ENNReal)
    (ν : Measure ((ℝ × ℝ) × Y)) (μ : Measure X)
    (Ξ : ((ℝ × ℝ) × Y) → X) (p q : X → ℝ)
    (coordinateError : ((ℝ × ℝ) × Y) → ℝ)
    (hjoint : squareSignJointLaw κ sourceWeight = ν)
    (hΞ : Measurable Ξ) (hphysical : Measure.map Ξ ν = μ)
    (hphysical_meas : AEStronglyMeasurable (fun x => ‖p x - q x‖) μ)
    (hcoordinate : (fun a => ‖p (Ξ a) - q (Ξ a)‖) =ᵐ[ν] coordinateError) :
    (∫ x, ‖p x - q x‖ ∂μ) = ∫ a, coordinateError a ∂ν := by
  subst ν
  exact physical_l1_eq_coordinate_l1_of_map (squareSignJointLaw κ sourceWeight)
    μ Ξ p q coordinateError hΞ hphysical hphysical_meas hcoordinate

/-- The measure-level premise needed to use the preceding theorem factors into
the square/sign joint pushforward followed by a physical coordinate map.  This
is an exact composition identity, and does not assert either premise. -/
theorem map_physical_after_squareSignJoint_eq_of_joint_map
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (κ : Measure (ℝ × Y)) (coordinateWeight : (ℝ × Y) → ENNReal)
    (Ξ : ((ℝ × ℝ) × Y) → X)
    (hΞ : Measurable Ξ) :
    Measure.map (Ξ ∘ squareSignJointCoordinate) (κ.withDensity coordinateWeight) =
      Measure.map Ξ (Measure.map squareSignJointCoordinate
        (κ.withDensity coordinateWeight)) := by
  rw [Measure.map_map hΞ measurable_squareSignJointCoordinate]

end
end VPSP.R7SquareSignJointLawTransport20260923

#print axioms VPSP.R7SquareSignJointLawTransport20260923.measurable_real_sign
#print axioms VPSP.R7SquareSignJointLawTransport20260923.measurable_squareSignJointCoordinate
#print axioms VPSP.R7SquareSignJointLawTransport20260923.physical_l1_eq_squareSignJoint_coordinate_of_weighted_map
#print axioms VPSP.R7SquareSignJointLawTransport20260923.physical_l1_eq_branchJoint_l1_of_law
#print axioms VPSP.R7SquareSignJointLawTransport20260923.map_physical_after_squareSignJoint_eq_of_joint_map
