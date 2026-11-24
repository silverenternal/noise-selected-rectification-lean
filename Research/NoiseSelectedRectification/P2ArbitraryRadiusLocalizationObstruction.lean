import Research.NoiseSelectedRectification.P1SmallRadiusIncidenceBudget
import Research.NoiseSelectedRectification.P2FiniteLeastIndexAllocationObstruction

/-!
# Arbitrary-radius localization obstruction

The allocation API contains no radius function. Consequently a cell-to-small-
radius inclusion cannot be derived for an arbitrary caller-supplied radius.
This is a finite kernel-checked witness; it does not rule out a future
geometrically defined radius with a separately proved localization theorem.
-/

namespace VPSP.P2ArbitraryRadiusLocalizationObstruction

open Set
open VPSP.P1SmallRadiusIncidenceBudget
open VPSP.P2FiniteLeastIndexAllocationObstruction

noncomputable section

/-- The first nonempty open allocation source is not contained in the
small-radius set for the unrelated constant-one radius and zero threshold. -/
theorem U0_not_subset_constantOne_smallRadius :
    ¬ U0 ⊆ smallRadiusSet (fun _ : ℝ × ℝ => (1 : ℝ)) 0 0 := by
  intro hsubset
  have hU0 : ((0 : ℝ), (0 : ℝ)) ∈ U0 := by
    norm_num [U0]
  have hsmall := hsubset hU0
  norm_num [smallRadiusSet] at hsmall

/-- The same obstruction already holds at positive noise: fixed nonempty
allocation sources cannot enter a shrinking sublevel set for an unrelated
strictly positive radius. -/
theorem U0_not_subset_constantOne_smallRadius_half :
    ¬ U0 ⊆ smallRadiusSet (fun _ : ℝ × ℝ => (1 : ℝ)) 1 (1 / 2) := by
  intro hsubset
  have hU0 : ((0 : ℝ), (0 : ℝ)) ∈ U0 := by
    norm_num [U0]
  have hsmall := hsubset hU0
  norm_num [smallRadiusSet] at hsmall

end

end VPSP.P2ArbitraryRadiusLocalizationObstruction

#print axioms VPSP.P2ArbitraryRadiusLocalizationObstruction.U0_not_subset_constantOne_smallRadius
#print axioms VPSP.P2ArbitraryRadiusLocalizationObstruction.U0_not_subset_constantOne_smallRadius_half
