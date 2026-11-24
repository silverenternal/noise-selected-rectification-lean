import Mathlib
import Research.NoiseSelectedRectification.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
import Research.NoiseSelectedRectification.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924

/-!
# Full-line finite moments for the fixed weighted R4 profiles

The two fixed profiles which occur after the order-sensitive contact scalings
are integrable on all of `ℝ`.  Consequently, their nonnegative mass on any
closed left or right halfline is bounded by the corresponding full-line
moment.  This file deliberately leaves those full-line moments unevaluated.
-/

namespace VPSP.R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924

noncomputable section

open MeasureTheory Set
open VPSP.R4BranchAdaptedLeftTransformedMajorantAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineMajorantAtom20260924
open VPSP.R4BranchAdaptedRightWeightedTransformedProfileIntegrabilityAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedTransformedProfileIntegrabilityAtom20260924
open VPSP.R4BranchAdaptedLeftWeightedHalflineIntegralTransportAtom20260924
open VPSP.R4BranchAdaptedRightWeightedHalflineIntegralTransportAtom20260924

/-- The weighted fixed left profile has a finite full-line moment.  Its decay
order is the left contact order `m`; the frozen right order remains `n`. -/
theorem integrable_leftWeightedTransformedProfile {m n : ℕ} {α : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) :
    Integrable (leftWeightedTransformedProfile m n α) volume := by
  have hleft : Integrable (leftWeightedTransformedProfile m n α)
      (volume.restrict (Iic (0 : ℝ))) :=
    integrableOn_leftWeightedTransformedProfile_Iic hm hα le_rfl
  have hright : Integrable (leftWeightedTransformedProfile m n α)
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_leftWeightedTransformedProfile_Ioi hm hα
  apply integrableOn_univ.mp
  have hcover : Iic (0 : ℝ) ∪ Ioi 0 = Set.univ := by
    ext u
    simp
  rw [← hcover]
  exact IntegrableOn.union hleft hright

/-- The weighted fixed right profile has a finite full-line moment.  Its decay
order is the right contact order `n`; the frozen left order remains `m`. -/
theorem integrable_rightWeightedTransformedProfile {m n : ℕ} {α : ℝ}
    (hn : 0 < n) (hα : 0 ≤ α) :
    Integrable (rightWeightedTransformedProfile m n α) volume := by
  have hleft : Integrable (rightWeightedTransformedProfile m n α)
      (volume.restrict (Iio (0 : ℝ))) := by
    have hpositive := integrableOn_rightWeightedTransformedProfile_Ioi
      (m := m) (n := n) hn hα
    have hnegative :=
      (MeasurePreserving.integrableOn_comp_preimage
        (Measure.measurePreserving_neg volume)
        (Homeomorph.neg ℝ).measurableEmbedding).2 hpositive
    rw [show (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext; simp] at hnegative
    change IntegrableOn (rightWeightedTransformedProfile m n α) (Iio 0) volume
    convert hnegative using 1
    funext u
    simp [rightWeightedTransformedProfile]
  have hright : Integrable (rightWeightedTransformedProfile m n α)
      (volume.restrict (Ici (0 : ℝ))) :=
    integrableOn_rightWeightedTransformedProfile_Ici hn hα le_rfl
  apply integrableOn_univ.mp
  have hcover : Iio (0 : ℝ) ∪ Ici 0 = Set.univ := by
    ext u
    simp
  rw [← hcover]
  exact IntegrableOn.union hleft hright

private theorem leftWeightedTransformedProfile_nonneg (m n : ℕ) (α u : ℝ) :
    0 ≤ leftWeightedTransformedProfile m n α u := by
  unfold leftWeightedTransformedProfile leftTransformedMajorant
  positivity

private theorem rightWeightedTransformedProfile_nonneg (m n : ℕ) (α u : ℝ) :
    0 ≤ rightWeightedTransformedProfile m n α u := by
  unfold rightWeightedTransformedProfile
  positivity

/-- Any closed left-halfline mass of the nonnegative fixed left profile is at
most its unevaluated full-line moment. -/
theorem integral_Iic_leftWeightedTransformedProfile_le_full {m n : ℕ} {α a : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) :
    (∫ u in Iic a, leftWeightedTransformedProfile m n α u) ≤
      ∫ u : ℝ, leftWeightedTransformedProfile m n α u := by
  apply integral_mono_measure Measure.restrict_le_self
  · filter_upwards [] with u
    exact leftWeightedTransformedProfile_nonneg m n α u
  · exact integrable_leftWeightedTransformedProfile hm hα

/-- Any closed right-halfline mass of the nonnegative fixed left profile is at
most its unevaluated full-line moment. -/
theorem integral_Ici_leftWeightedTransformedProfile_le_full {m n : ℕ} {α a : ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) :
    (∫ u in Ici a, leftWeightedTransformedProfile m n α u) ≤
      ∫ u : ℝ, leftWeightedTransformedProfile m n α u := by
  apply integral_mono_measure Measure.restrict_le_self
  · filter_upwards [] with u
    exact leftWeightedTransformedProfile_nonneg m n α u
  · exact integrable_leftWeightedTransformedProfile hm hα

/-- Any closed left-halfline mass of the nonnegative fixed right profile is at
most its unevaluated full-line moment. -/
theorem integral_Iic_rightWeightedTransformedProfile_le_full {m n : ℕ} {α a : ℝ}
    (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ u in Iic a, rightWeightedTransformedProfile m n α u) ≤
      ∫ u : ℝ, rightWeightedTransformedProfile m n α u := by
  apply integral_mono_measure Measure.restrict_le_self
  · filter_upwards [] with u
    exact rightWeightedTransformedProfile_nonneg m n α u
  · exact integrable_rightWeightedTransformedProfile hn hα

/-- Any closed right-halfline mass of the nonnegative fixed right profile is
at most its unevaluated full-line moment. -/
theorem integral_Ici_rightWeightedTransformedProfile_le_full {m n : ℕ} {α a : ℝ}
    (hn : 0 < n) (hα : 0 ≤ α) :
    (∫ u in Ici a, rightWeightedTransformedProfile m n α u) ≤
      ∫ u : ℝ, rightWeightedTransformedProfile m n α u := by
  apply integral_mono_measure Measure.restrict_le_self
  · filter_upwards [] with u
    exact rightWeightedTransformedProfile_nonneg m n α u
  · exact integrable_rightWeightedTransformedProfile hn hα

#print axioms integrable_leftWeightedTransformedProfile
#print axioms integrable_rightWeightedTransformedProfile
#print axioms integral_Iic_leftWeightedTransformedProfile_le_full
#print axioms integral_Ici_leftWeightedTransformedProfile_le_full
#print axioms integral_Iic_rightWeightedTransformedProfile_le_full
#print axioms integral_Ici_rightWeightedTransformedProfile_le_full

end

end VPSP.R4BranchAdaptedFixedWeightedProfileFullLineMoment20260924
