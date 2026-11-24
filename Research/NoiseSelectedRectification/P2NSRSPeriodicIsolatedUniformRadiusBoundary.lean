import Research.NoiseSelectedRectification.P2NSRSPeriodicIsolatedLocalInverseTransport
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionPhysicalAllocation

/-!
# Boundary for uniform periodic isolated-root radii

The physical isolated boxes are exactly equivariant under the periodic source
translation.  This records the final elementary transport step needed for a
uniform local-inverse radius.  The missing input is deliberately stated
separately: an eventually-germ equality, even one available at every root,
does not supply one radius valid for all roots.
-/

namespace VPSP.P2NSRSPeriodicIsolatedUniformRadiusBoundary

open Set Metric
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSPeriodicIsolatedGermTransport
open VPSP.P2NSRSPeriodicIsolatedPlaneAffineConjugacy

noncomputable section

/-- The ambient source translation carries the literal root-zero physical
box into the literal box at root `n`. -/
theorem periodicIsolatedPlaneSourceTranslation_maps_tube_zero
    (n : ℤ) (x : Plane)
    (hx : x ∈ planeToPair ⁻¹' periodicIsolatedTube 0) :
    periodicIsolatedPlaneSourceTranslation n x ∈
      planeToPair ⁻¹' periodicIsolatedTube n := by
  change periodicIsolatedSourceTranslation n (planeToPair x) ∈ periodicIsolatedTube n
  change ((n : ℝ) + (planeToPair x).1, (planeToPair x).2) ∈
    Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4) ×ˢ Ioo (1 / 2 : ℝ) (3 / 2)
  change planeToPair x ∈ periodicIsolatedTube 0 at hx
  unfold periodicIsolatedTube at hx
  norm_num [Set.mem_prod, Set.mem_Ioo] at hx
  constructor
  · constructor <;> linarith [hx.1.1, hx.1.2]
  · exact hx.2

/-- A uniform coordinate-ball transport hypothesis immediately turns the
root-zero physical containment into one common physical radius.  This is
kept conditional because the available strict-inverse theorem provides only
rootwise eventual equality, rather than this ball-uniform premise. -/
theorem uniform_closedBall_containment_of_uniform_coordinate_transport
    {A : Type*} [PseudoMetricSpace A]
    (Xi0 : A → Plane) (p0 : A) (r : ℝ)
    (Xi : ℤ → A → Plane) (Q : ℤ → A → A)
    (hroot : Xi0 '' closedBall p0 r ⊆ planeToPair ⁻¹' periodicIsolatedTube 0)
    (htransport : ∀ n q, q ∈ closedBall p0 r →
      periodicIsolatedPlaneSourceTranslation n (Xi0 q) = Xi n (Q n q)) :
    ∀ n, (Xi n) '' (Q n '' closedBall p0 r) ⊆
      planeToPair ⁻¹' periodicIsolatedTube n := by
  intro n z hz
  rcases hz with ⟨q, ⟨u, hu, rfl⟩, rfl⟩
  rw [← htransport n u hu]
  exact periodicIsolatedPlaneSourceTranslation_maps_tube_zero n _ (hroot ⟨u, hu, rfl⟩)

end
end VPSP.P2NSRSPeriodicIsolatedUniformRadiusBoundary

#print axioms VPSP.P2NSRSPeriodicIsolatedUniformRadiusBoundary.periodicIsolatedPlaneSourceTranslation_maps_tube_zero
#print axioms VPSP.P2NSRSPeriodicIsolatedUniformRadiusBoundary.uniform_closedBall_containment_of_uniform_coordinate_transport
