import Mathlib

namespace VPSP.N2PhysicalGqSliceFiniteHeadAssembly20260925

open scoped BigOperators ENNReal

noncomputable section

/-- Finite labelled slice masses can be charged to distinct owner masses.  The
injectivity premise is explicit: without it, repeated labels would count the
same stratum budget repeatedly and no such aggregate bound is valid. -/
theorem finset_slice_mass_le_image_stratum_mass
    {ι : Type*} [DecidableEq ι]
    (head : Finset ℕ) (label : ℕ → ι)
    (sliceMass : ℕ → ℝ≥0∞) (stratumMass : ι → ℝ≥0∞)
    (hbound : ∀ n ∈ head, sliceMass n ≤ stratumMass (label n))
    (hinj : Set.InjOn label (head : Set ℕ)) :
    head.sum (fun n => sliceMass n) ≤
      (head.image label).sum (fun a => stratumMass a) := by
  calc
    head.sum (fun n => sliceMass n) ≤
        head.sum (fun n => stratumMass (label n)) :=
      Finset.sum_le_sum hbound
    _ = (head.image label).sum (fun a => stratumMass a) := by
      symm
      exact Finset.sum_image hinj

end
end VPSP.N2PhysicalGqSliceFiniteHeadAssembly20260925

#print axioms VPSP.N2PhysicalGqSliceFiniteHeadAssembly20260925.finset_slice_mass_le_image_stratum_mass
