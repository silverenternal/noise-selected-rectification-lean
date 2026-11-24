import Mathlib

/-! A proof-search experiment for the G2 kernel-stability premise.
Constant rank does not mean that kernels agree as subspaces.
This does not obstruct varying-kernel normal trivializations. -/
namespace VPSP.P2KernelStabilitySearch

noncomputable section

def energyCoordinate (p : ℝ × ℝ) : ℝ := p.1 + p.2 ^ 2

def derivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem contDiff_energyCoordinate : ContDiff ℝ ⊤ energyCoordinate := by
  unfold energyCoordinate
  fun_prop

theorem hasFDerivAt_energyCoordinate (p : ℝ × ℝ) :
    HasFDerivAt energyCoordinate (derivative p) p := by
  change HasFDerivAt (fun q : ℝ × ℝ => q.1 + q.2 ^ 2) _ p
  simpa only [derivative, Pi.add_def, pow_one, Nat.cast_ofNat, Nat.reduceSub, nsmul_eq_mul] using
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)

theorem fderiv_energyCoordinate (p : ℝ × ℝ) :
    fderiv ℝ energyCoordinate p = derivative p := by
  have h := hasFDerivAt_energyCoordinate p
  exact HasFDerivAt.fderiv h

theorem derivative_surjective (p : ℝ × ℝ) :
    Function.Surjective (derivative p) := by
  intro z
  exact ⟨(z, 0), by simp [derivative]⟩

theorem derivative_rank_one (p : ℝ × ℝ) :
    Module.finrank ℝ (LinearMap.range (derivative p).toLinearMap) = 1 := by
  rw [LinearMap.range_eq_top.mpr (derivative_surjective p)]
  simp

theorem kernels_differ :
    (derivative (0, 0)).toLinearMap.ker ≠
      (derivative (-1, 1)).toLinearMap.ker := by
  intro h
  have hz : (0, 1) ∈ (derivative (0, 0)).toLinearMap.ker := by
    simp [derivative]
  rw [h] at hz
  norm_num [derivative] at hz

theorem same_fibre : energyCoordinate (0, 0) = energyCoordinate (-1, 1) := by
  norm_num [energyCoordinate]

theorem actual_fderiv_rank_one (p : ℝ × ℝ) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ energyCoordinate p).toLinearMap) = 1 := by
  rw [fderiv_energyCoordinate]
  exact derivative_rank_one p

theorem actual_fderiv_kernels_differ_on_fibre :
    energyCoordinate (0, 0) = energyCoordinate (-1, 1) ∧
    (fderiv ℝ energyCoordinate (0, 0)).toLinearMap.ker ≠
      (fderiv ℝ energyCoordinate (-1, 1)).toLinearMap.ker := by
  simp only [fderiv_energyCoordinate]
  exact ⟨same_fibre, kernels_differ⟩

end
end VPSP.P2KernelStabilitySearch

#print axioms VPSP.P2KernelStabilitySearch.contDiff_energyCoordinate
#print axioms VPSP.P2KernelStabilitySearch.hasFDerivAt_energyCoordinate
#print axioms VPSP.P2KernelStabilitySearch.derivative_rank_one
#print axioms VPSP.P2KernelStabilitySearch.kernels_differ

#print axioms VPSP.P2KernelStabilitySearch.actual_fderiv_rank_one
#print axioms VPSP.P2KernelStabilitySearch.actual_fderiv_kernels_differ_on_fibre
