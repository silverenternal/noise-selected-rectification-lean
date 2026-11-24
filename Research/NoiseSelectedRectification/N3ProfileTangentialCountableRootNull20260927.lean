import Research.NoiseSelectedRectification.N3ProfileTangentialAtomlessness20260927
import Research.NoiseSelectedRectification.N2ProfileRootBoxCountableReassembly20260927

/-! Countable root-set strengthening of the planar-density atomlessness
lemma.  The complete root support, not merely one singleton, is invisible to
every finite-noise tangential marginal with a planar density. -/

namespace VPSP.N3ProfileTangentialCountableRootNull20260927

open MeasureTheory Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N3ProfileTangentialAtomlessness20260927
open scoped ENNReal

theorem map_fst_withDensity_countable_zero
    (w : ℝ × ℝ → ℝ≥0∞) {C : Set ℝ} (hC : C.Countable) :
    (((volume : Measure (ℝ × ℝ)).withDensity w).map Prod.fst) C = 0 := by
  letI : NullSingletonClass
      (((volume : Measure (ℝ × ℝ)).withDensity w).map Prod.fst) :=
    ⟨fun a => map_fst_withDensity_singleton_zero w a⟩
  exact hC.measure_zero _

def tangentialRootSet (profile : PeriodicSimpleRootProfile) : Set ℝ :=
  Set.range (fun i : RootLabel profile => profile.periodicRootPoint i.1.1 i.2)

theorem tangentialRootSet_eq_repeatedRoots
    (profile : PeriodicSimpleRootProfile) :
    tangentialRootSet profile = profile.repeatedRoots := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.2, i.1.1, i.1.2, rfl⟩
  · rintro ⟨n, r, hr, rfl⟩
    exact ⟨(⟨r, hr⟩, n), rfl⟩

theorem tangentialRootSet_countable (profile : PeriodicSimpleRootProfile) :
    (tangentialRootSet profile).Countable := by
  unfold tangentialRootSet
  exact Set.countable_range _

theorem profile_marginal_rootSet_zero
    (profile : PeriodicSimpleRootProfile) (w : ℝ × ℝ → ℝ≥0∞) :
    (((volume : Measure (ℝ × ℝ)).withDensity w).map Prod.fst)
      (tangentialRootSet profile) = 0 :=
  map_fst_withDensity_countable_zero w (tangentialRootSet_countable profile)

end VPSP.N3ProfileTangentialCountableRootNull20260927

#print axioms VPSP.N3ProfileTangentialCountableRootNull20260927.profile_marginal_rootSet_zero
#print axioms VPSP.N3ProfileTangentialCountableRootNull20260927.tangentialRootSet_eq_repeatedRoots
