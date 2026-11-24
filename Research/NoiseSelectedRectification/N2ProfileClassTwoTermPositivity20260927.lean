import Research.NoiseSelectedRectification.N2ProfileClassFullEvidenceConsumer20260927
import Research.NoiseSelectedRectification.N2ProfileClassIsolatedSeries20260927
import Research.NoiseSelectedRectification.N2ProfileClassFullEvidenceFromGeometry20260927

/-! Positivity of both coefficients in the periodic simple-root profile
class. -/

namespace VPSP.N2ProfileClassTwoTermPositivity20260927

open Filter Topology MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassIsolatedSeries20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N2ProfileClassFullEvidenceConsumer20260927
open VPSP.N2ProfileClassSheetSecondOrder20260927
open VPSP.N2ProfileClassFGeometry20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

theorem profileSheetFirstCoefficient_pos (profile : PeriodicSimpleRootProfile) :
    0 < profileSheetFirstCoefficient profile := by
  unfold profileSheetFirstCoefficient
  apply mul_pos (standardGaussianNormalizingConstant_pos 2)
  have hcont : Continuous (sheetLimit profile) := by
    rw [show sheetLimit profile = fun p : ℝ × ℝ =>
      Real.exp (-(p.1 ^ 2) / 2) *
        Real.exp (-(p.2 ^ 2 * (profile.g p.1 ^ 2 + 1)) / 2) from
      funext (sheetLimit_explicit profile)]
    have hg : Continuous profile.g := profile.contDiff_three.continuous
    fun_prop
  apply integral_pos_of_integrable_nonneg_nonzero hcont
    (integrable_sheetLimit profile) (x := ((0 : ℝ), (0 : ℝ)))
  · intro p
    rw [sheetLimit_explicit]
    exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  · simp [sheetLimit_explicit]

theorem isolatedCellCoefficient_pos (profile : PeriodicSimpleRootProfile)
    (i : RootLabel profile) : 0 < isolatedCellCoefficient profile i := by
  unfold isolatedCellCoefficient
  obtain ⟨gamma, hgamma, hderiv⟩ := profile.root_derivative_lower
  have hroot : profile.g (profile.periodicRootPoint i.1.1 i.2) = 0 :=
    profile.periodicRootPoint_is_root i.1.2 i.2
  have hden : 0 < |deriv profile.g (profile.periodicRootPoint i.1.1 i.2)| :=
    lt_of_lt_of_le hgamma (hderiv _ hroot)
  rw [← deriv_periodicRootPoint profile i.1.1 i.2]
  exact div_pos (Real.exp_pos _) hden

theorem summable_isolatedCellCoefficient (profile : PeriodicSimpleRootProfile) :
    Summable (isolatedCellCoefficient profile) := by
  obtain ⟨gamma, hgamma, hderiv⟩ := profile.root_derivative_lower
  have hbase := (summable_all_periodicRoot_gaussian profile).mul_left gamma⁻¹
  apply hbase.of_nonneg_of_le
  · intro i
    exact (isolatedCellCoefficient_pos profile i).le
  · intro i
    let a := profile.periodicRootPoint i.1.1 i.2
    have hroot : profile.g a = 0 := profile.periodicRootPoint_is_root i.1.2 i.2
    have hden : gamma ≤ |deriv profile.g a| := hderiv a hroot
    have hdenpos : 0 < |deriv profile.g a| := lt_of_lt_of_le hgamma hden
    have hexp : Real.exp (-((a ^ 2 + 1) / 2)) ≤ Real.exp (-(a ^ 2) / 4) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg a]
    unfold isolatedCellCoefficient
    rw [← deriv_periodicRootPoint profile i.1.1 i.2]
    have hfrac := div_le_div_of_nonneg_right hexp hdenpos.le
    have hinv : (Real.exp (-(a ^ 2) / 4) / |deriv profile.g a|) ≤
        gamma⁻¹ * Real.exp (-(a ^ 2) / 4) := by
      rw [div_eq_mul_inv]
      calc
        Real.exp (-(a ^ 2) / 4) * |deriv profile.g a|⁻¹ =
            |deriv profile.g a|⁻¹ * Real.exp (-(a ^ 2) / 4) := by ring
        _ ≤ gamma⁻¹ * Real.exp (-(a ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right
            (by simpa [one_div] using one_div_le_one_div_of_le hgamma hden)
            (Real.exp_nonneg _)
    dsimp [a] at hfrac hinv
    convert hfrac.trans hinv using 1 <;> congr 1 <;> ring

theorem isolatedTotalCoefficient_pos (profile : PeriodicSimpleRootProfile) :
    0 < ∑' i : RootLabel profile, isolatedCellCoefficient profile i := by
  obtain ⟨r, hr⟩ := profile.roots_nonempty
  let i : RootLabel profile := (⟨r, hr⟩, 0)
  exact (summable_isolatedCellCoefficient profile).tsum_pos
    (fun j => (isolatedCellCoefficient_pos profile j).le)
    i (isolatedCellCoefficient_pos profile i)

/-- Every periodic simple-root profile has a genuine Gaussian-prior
full-evidence expansion with both coefficients strictly positive. -/
theorem profileClassFullEvidence_unconditional_twoTerm
    (profile : PeriodicSimpleRootProfile) :
    (0 < profileSheetFirstCoefficient profile ∧
      0 < ∑' i : RootLabel profile, isolatedCellCoefficient profile i) ∧
    Tendsto (fun epsilon : ℝ =>
      (profileClassFullEvidence profile epsilon -
        profileSheetFirstCoefficient profile * epsilon -
          (∑' i : RootLabel profile, isolatedCellCoefficient profile i) *
            epsilon ^ 2) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨rho, hrho, hrhoUpper, hroot⟩ :=
    exists_profileClassPhysicalRootUnionMass_secondOrder_limit profile
  exact ⟨⟨profileSheetFirstCoefficient_pos profile,
      isolatedTotalCoefficient_pos profile⟩,
    profileClassFullEvidence_secondOrder_of_rootUnionLimit profile hrho
      hrhoUpper.le hroot⟩

#print axioms VPSP.N2ProfileClassTwoTermPositivity20260927.profileSheetFirstCoefficient_pos
#print axioms VPSP.N2ProfileClassTwoTermPositivity20260927.isolatedTotalCoefficient_pos
#print axioms VPSP.N2ProfileClassTwoTermPositivity20260927.profileClassFullEvidence_unconditional_twoTerm

end
end VPSP.N2ProfileClassTwoTermPositivity20260927
