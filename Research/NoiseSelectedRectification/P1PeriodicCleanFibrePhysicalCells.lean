import Research.NoiseSelectedRectification.P1PeriodicCleanFibreClass

/-!
# Literal physical cells for the periodic simple-root family

These sets live in the original `(x,y)` state space.  They are deliberately
not a tagged branch space: once P1 derives a uniform separation of periodic
root centres, the lemmas below certify that their allocated tubes are actually
disjoint and do not overlap the selected sheet strip.
-/

namespace VPSP.P1PeriodicCleanFibrePhysicalCells

open Set
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile

noncomputable section

/-- Physical strip around the selected noncompact sheet. -/
def sheetStrip (delta : ℝ) : Set (ℝ × ℝ) := {z | |z.2| < delta}

/-- Physical box around one literal translated root point. -/
def isolatedCell (profile : PeriodicSimpleRootProfile)
    (r : ℝ) (n : ℤ) (delta : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - profile.periodicRootPoint r n| < delta ∧ |z.2 - 1| < delta}

/-- The selected sheet strip and every isolated cell are physically disjoint
at any radius below one half; this does not depend on an enumeration. -/
theorem sheetStrip_disjoint_isolatedCell (profile : PeriodicSimpleRootProfile)
    (r : ℝ) (n : ℤ) {delta : ℝ} (hdelta : delta < 1 / 2) :
    Disjoint (sheetStrip delta) (isolatedCell profile r n delta) := by
  refine Set.disjoint_left.2 ?_
  intro z hz_sheet hz_cell
  have hy_upper : z.2 < delta := lt_of_le_of_lt (le_abs_self _) hz_sheet
  have hy_lower : 1 - delta < z.2 := by
    have hlower : -delta < z.2 - 1 := (abs_lt.mp hz_cell.2).1
    linarith
  linarith

/-- A centre-separation condition makes two physical isolated cells disjoint.
P1 supplies this condition from the finite root pattern in one period. -/
theorem isolatedCell_disjoint_of_center_separation
    (profile : PeriodicSimpleRootProfile) (r s : ℝ) (n m : ℤ) {delta : ℝ}
    (hseparation : 2 * delta ≤
      |profile.periodicRootPoint r n - profile.periodicRootPoint s m|) :
    Disjoint (isolatedCell profile r n delta) (isolatedCell profile s m delta) := by
  refine Set.disjoint_left.2 ?_
  intro z hz_left hz_right
  have hleft : |profile.periodicRootPoint r n - z.1| < delta := by
    simpa [abs_sub_comm] using hz_left.1
  have hright : |z.1 - profile.periodicRootPoint s m| < delta := hz_right.1
  have htriangle :
      |profile.periodicRootPoint r n - profile.periodicRootPoint s m| ≤
        |profile.periodicRootPoint r n - z.1| +
          |z.1 - profile.periodicRootPoint s m| := by
    calc
      |profile.periodicRootPoint r n - profile.periodicRootPoint s m| =
          |(profile.periodicRootPoint r n - z.1) +
            (z.1 - profile.periodicRootPoint s m)| := by
        congr 1
        ring
      _ ≤ |profile.periodicRootPoint r n - z.1| +
          |z.1 - profile.periodicRootPoint s m| := abs_add_le _ _
  have hstrict :
      |profile.periodicRootPoint r n - profile.periodicRootPoint s m| < 2 * delta := by
    calc
      |profile.periodicRootPoint r n - profile.periodicRootPoint s m| ≤
          |profile.periodicRootPoint r n - z.1| +
            |z.1 - profile.periodicRootPoint s m| := htriangle
      _ < delta + delta := add_lt_add hleft hright
      _ = 2 * delta := by ring
  exact (not_lt_of_ge hseparation) hstrict

/-- A genuine periodic zero gives a point in the corresponding physical cell
for every positive radius. -/
theorem periodic_root_mem_isolatedCell (profile : PeriodicSimpleRootProfile)
    {r : ℝ} (_hr : r ∈ profile.roots) (n : ℤ) {delta : ℝ} (hdelta : 0 < delta) :
    (profile.periodicRootPoint r n, 1) ∈ isolatedCell profile r n delta := by
  constructor <;> simp [hdelta]

end

end VPSP.P1PeriodicCleanFibrePhysicalCells

#print axioms VPSP.P1PeriodicCleanFibrePhysicalCells.isolatedCell_disjoint_of_center_separation
