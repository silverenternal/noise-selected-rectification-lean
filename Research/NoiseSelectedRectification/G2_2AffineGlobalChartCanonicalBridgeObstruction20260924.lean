import Research.NoiseSelectedRectification.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924

/-!
# Global affine-chart / selected-canonical-source bridge obstruction

An explicit global affine chart may have an everywhere-defined inverse and
constant derivative.  The existing canonical COV consumer nevertheless asks
for containment in the source selected by the strict-IFT constructor.  This
small countermodel proves that global-chart validity and the minimal local
source contract do not entail that containment.

It does not assert that the selected Mathlib source for the affine sheet fails
to contain a common ball.  It only prevents an explicit chart from being
silently substituted for the current selected canonical chart.
-/

namespace VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

open Set Metric
open VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924
open VPSP.G2_2AffineSheetSkeleton20260923 VPSP.P2AffineSheetGeometry
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSPositiveWitnessOwnership

/-- The literal affine-sheet global product coordinate `(s,v) ↦ (v,s)`. -/
noncomputable def affineSheetGlobalProductCoordinate (z : NSRSAmbient 2) : ℝ × ℝ :=
  ((planeToPair z).2, (planeToPair z).1)

/-- Its explicit inverse. -/
noncomputable def affineSheetGlobalProductCoordinateInv (p : ℝ × ℝ) : NSRSAmbient 2 :=
  pairToPlane (p.2, p.1)

/-- The displayed affine coordinate is globally invertible in the ambient
Euclidean representation.  This is a fact about the explicit chart itself;
it says nothing about a selected strict-IFT source. -/
theorem affineSheetGlobalProductCoordinate_left_inv : Function.LeftInverse
    affineSheetGlobalProductCoordinateInv affineSheetGlobalProductCoordinate := by
  intro z
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [affineSheetGlobalProductCoordinate,
    affineSheetGlobalProductCoordinateInv, planeToPair, pairToPlane]

/-- The explicit inverse also reconstructs every product coordinate. -/
theorem affineSheetGlobalProductCoordinate_right_inv : Function.RightInverse
    affineSheetGlobalProductCoordinateInv affineSheetGlobalProductCoordinate := by
  rintro ⟨s, v⟩
  simp [affineSheetGlobalProductCoordinate, affineSheetGlobalProductCoordinateInv,
    planeToPair_pairToPlane]

/-- A minimal explicit global affine chart. -/
def explicitGlobalAffineChart : ℝ → ℝ := id

/-- Its inverse is itself, so this coordinate model is globally valid. -/
theorem explicitGlobalAffineChart_left_inv : Function.LeftInverse
    explicitGlobalAffineChart explicitGlobalAffineChart := by
  intro x
  rfl

/-- The same fact gives a globally valid inverse in the opposite direction. -/
theorem explicitGlobalAffineChart_right_inv : Function.RightInverse
    explicitGlobalAffineChart explicitGlobalAffineChart := by
  intro x
  rfl

/-- The explicit global chart is continuous. -/
theorem continuous_explicitGlobalAffineChart : Continuous explicitGlobalAffineChart := by
  simpa only [explicitGlobalAffineChart] using (continuous_id : Continuous fun x : ℝ => x)

/-- Even a globally valid explicit affine chart does not force its entire
source to lie in an independently selected local source. -/
theorem global_chart_does_not_imply_selected_source_bridge :
    ¬ ∀ x : ℝ, (Set.univ : Set ℝ) ⊆ nonNaturalLocalSource x := by
  intro h
  have hmem := h 0 (show (2 : ℝ) ∈ Set.univ by simp)
  change (2 : ℝ) ∈ Metric.ball 0 (0 ^ 2 + 1) at hmem
  rw [Metric.mem_ball] at hmem
  norm_num [Real.dist_eq] at hmem

/-- Consequently, adding only global-chart validity to the local source
contract cannot derive the containment used by the current canonical COV
consumer. -/
theorem global_chart_and_local_source_contract_do_not_imply_bridge :
    ∃ source : ℝ → Set ℝ,
      IsLocalSource source ∧
      Function.LeftInverse explicitGlobalAffineChart explicitGlobalAffineChart ∧
      Function.RightInverse explicitGlobalAffineChart explicitGlobalAffineChart ∧
      ¬ ∀ x : ℝ, (Set.univ : Set ℝ) ⊆ source x := by
  exact ⟨nonNaturalLocalSource, nonNaturalLocalSource_isLocal,
    explicitGlobalAffineChart_left_inv, explicitGlobalAffineChart_right_inv,
    global_chart_does_not_imply_selected_source_bridge⟩

end VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924

#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.affineSheetGlobalProductCoordinate_left_inv
#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.affineSheetGlobalProductCoordinate_right_inv
#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.explicitGlobalAffineChart_left_inv
#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.continuous_explicitGlobalAffineChart
#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.global_chart_does_not_imply_selected_source_bridge
#print axioms VPSP.G2_2AffineGlobalChartCanonicalBridgeObstruction20260924.global_chart_and_local_source_contract_do_not_imply_bridge
