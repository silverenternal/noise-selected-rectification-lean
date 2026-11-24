import Research.NoiseSelectedRectification.R7PhysicalPosteriorCoordinateTVBridge20260923

/-!
# R7 physical / coordinate `L¹` transport through a certified pushforward

The scalar critical-tail endpoint concerns a coordinate integral.  This module
states the exact measure-theoretic bridge by which that integral can become a
physical posterior-density discrepancy.  The transport is a *restricted or
weighted coordinate reference measure* `κ`; thus any Jacobian or
Radon--Nikodym factor belongs in `κ` (or must be proved before `hmap`).  Mere
set-image agreement does not establish `hmap`.
-/

namespace VPSP.R7PhysicalCoordinateL1MapTransport20260923

open Filter MeasureTheory Set Topology
open VPSP.R7PhysicalPosteriorCoordinateTVBridge20260923
open VPSP.R7CriticalLogTailEndpointComposition20260923

noncomputable section

/-- A measurable pushforward and an a.e. coordinate representation transport
an `L¹` density discrepancy exactly.  `κ` may already include the required
Jacobian/Radon--Nikodym weight. -/
theorem physical_l1_eq_coordinate_l1_of_map
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (κ : Measure A) (μ : Measure X) (Ξ : A → X)
    (p q : X → ℝ) (coordinateError : A → ℝ)
    (hΞ : Measurable Ξ)
    (hmap : Measure.map Ξ κ = μ)
    (hphysical_meas : AEStronglyMeasurable (fun x => ‖p x - q x‖) μ)
    (hcoordinate : (fun a => ‖p (Ξ a) - q (Ξ a)‖) =ᵐ[κ] coordinateError) :
    (∫ x, ‖p x - q x‖ ∂μ) = ∫ a, coordinateError a ∂κ := by
  rw [← hmap]
  rw [integral_map hΞ.aemeasurable]
  exact integral_congr_ae hcoordinate
  simpa [hmap] using hphysical_meas

/-- A Jacobian/Radon--Nikodym version of the preceding transport.  The
coordinate weight is an `ENNReal` density with respect to a base coordinate
measure; proving the displayed weighted pushforward remains the substantive
change-of-variables obligation. -/
theorem physical_l1_eq_coordinate_l1_of_weighted_map
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (κ : Measure A) (coordinateWeight : A → ENNReal) (μ : Measure X) (Ξ : A → X)
    (p q : X → ℝ) (coordinateError : A → ℝ)
    (hΞ : Measurable Ξ)
    (hmap : Measure.map Ξ (κ.withDensity coordinateWeight) = μ)
    (hphysical_meas : AEStronglyMeasurable (fun x => ‖p x - q x‖) μ)
    (hcoordinate : (fun a => ‖p (Ξ a) - q (Ξ a)‖) =ᵐ[κ.withDensity coordinateWeight]
      coordinateError) :
    (∫ x, ‖p x - q x‖ ∂μ) =
      ∫ a, coordinateError a ∂(κ.withDensity coordinateWeight) := by
  exact physical_l1_eq_coordinate_l1_of_map (κ.withDensity coordinateWeight) μ Ξ p q
    coordinateError hΞ hmap hphysical_meas hcoordinate

/-- The exact R7 missing coordinate identity can be factored into a genuine
pushforward certificate, an a.e. representation of the physical discrepancy,
and one scalar coordinate integral identity.  This is stronger evidence than
postulating the physical `L¹` equality directly, while deliberately retaining
all analytic obligations. -/
theorem physical_coordinate_l1_eq_critical_tail_of_map
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (κ : Measure A) (μ : Measure X) (Ξ : A → X)
    (p q : ℕ → X → ℝ) (coordinateError : ℕ → A → ℝ)
    (T normalizer : ℕ → ℝ)
    (hΞ : Measurable Ξ)
    (hmap : Measure.map Ξ κ = μ)
    (hphysical_meas : ∀ n,
      AEStronglyMeasurable (fun x => ‖p n x - q n x‖) μ)
    (hcoordinate : ∀ n,
      (fun a => ‖p n (Ξ a) - q n (Ξ a)‖) =ᵐ[κ] coordinateError n)
    (hcoordinate_tail : ∀ n, (∫ a, coordinateError n a ∂κ) =
      2 * (criticalPostRootTailMass n T / normalizer n)) :
    ∀ n, (∫ x, ‖p n x - q n x‖ ∂μ) =
      2 * (criticalPostRootTailMass n T / normalizer n) := by
  intro n
  rw [physical_l1_eq_coordinate_l1_of_map κ μ Ξ (p n) (q n)
    (coordinateError n) hΞ hmap (hphysical_meas n) (hcoordinate n)]
  exact hcoordinate_tail n

/-- Combining the certified map transport with the scalar R7 tail endpoint
produces physical-density TV convergence.  Probability-law identification is
still separate: `physicalDensityTV` is only the half-`L¹` expression. -/
theorem tendsto_physicalDensityTV_zero_of_coordinate_map
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (κ : Measure A) (μ : Measure X) (Ξ : A → X)
    (p q : ℕ → X → ℝ) (coordinateError : ℕ → A → ℝ)
    (T normalizer : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ,
      VPSP.R7LogTailScalarPhaseRootAtoms.scalarLogTailPhase
        1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0)
    (hnormalizer_one : ∀ n, 1 ≤ normalizer n)
    (hΞ : Measurable Ξ)
    (hmap : Measure.map Ξ κ = μ)
    (hphysical_meas : ∀ n,
      AEStronglyMeasurable (fun x => ‖p n x - q n x‖) μ)
    (hcoordinate : ∀ n,
      (fun a => ‖p n (Ξ a) - q n (Ξ a)‖) =ᵐ[κ] coordinateError n)
    (hcoordinate_tail : ∀ n, (∫ a, coordinateError n a ∂κ) =
      2 * (criticalPostRootTailMass n T / normalizer n))
    (htail_nonneg : ∀ n, 0 ≤ criticalPostRootTailMass n T) :
    Tendsto (fun n => physicalDensityTV μ (p n) (q n)) atTop (𝓝 0) := by
  apply tendsto_physicalDensityTV_zero_of_coordinate_l1 μ p q T normalizer
    hT_nonneg hroot hnormalizer_one
  · exact physical_coordinate_l1_eq_critical_tail_of_map κ μ Ξ p q coordinateError
      T normalizer hΞ hmap hphysical_meas hcoordinate hcoordinate_tail
  · exact htail_nonneg

end
end VPSP.R7PhysicalCoordinateL1MapTransport20260923

#print axioms VPSP.R7PhysicalCoordinateL1MapTransport20260923.physical_l1_eq_coordinate_l1_of_map
#print axioms VPSP.R7PhysicalCoordinateL1MapTransport20260923.physical_l1_eq_coordinate_l1_of_weighted_map
#print axioms VPSP.R7PhysicalCoordinateL1MapTransport20260923.physical_coordinate_l1_eq_critical_tail_of_map
#print axioms VPSP.R7PhysicalCoordinateL1MapTransport20260923.tendsto_physicalDensityTV_zero_of_coordinate_map
