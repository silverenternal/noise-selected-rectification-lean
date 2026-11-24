import Research.NoiseSelectedRectification.N3ProfileRootUnionConditionalAtomicLaw20260927

/-! Every positive-noise conditional law on the literal physical root-box
union has a genuinely positive normalizing mass. -/

namespace VPSP.N3ProfileRootUnionPositiveMass20260927

open Set MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.N2ProfileClassIsolatedPhysicalCOV20260927
open VPSP.N2ProfileClassIsolatedAtoms20260927
open VPSP.N2ProfileRootBoxCountableReassembly20260927
open VPSP.N2ProfileClassFullEvidenceFromGeometry20260927
open VPSP.N3ProfileRootUnionConditionalAtomicLaw20260927
open VPSP.N3ProfileClassPhysicalPosteriorBL20260927
open VPSP.N2ProfileClassPhysicalCemetery20260927
open VPSP.P2NSRSGaussianDensityPrior

noncomputable section

theorem profilePhysicalDensity_pos (profile : PeriodicSimpleRootProfile)
    (ε : ℝ) (z : ℝ × ℝ) : 0 < profilePhysicalDensity profile ε z := by
  unfold profilePhysicalDensity
  exact mul_pos (mul_pos (standardGaussianNormalizingConstant_pos 2)
    (Real.exp_pos _)) (Real.exp_pos _)

theorem rootUnionPhysicalMass_pos (profile : PeriodicSimpleRootProfile)
    {ρ ε : ℝ} (hρ : 0 < ρ) (_hε : 0 < ε) :
    0 < rootUnionPhysicalMass profile ρ ε := by
  let I : Set (ℝ × ℝ) := ⋃ i : RootLabel profile, rootBoxFamily profile ρ i
  have hIopen : IsOpen I := by
    dsimp [I]
    apply isOpen_iUnion
    intro i
    dsimp [rootBoxFamily, physicalRootBox]
    exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hInonempty : I.Nonempty := by
    obtain ⟨r, hr⟩ := profile.roots_nonempty
    let i : RootLabel profile := (⟨r, hr⟩, 0)
    refine ⟨(profile.periodicRootPoint r 0, 1), ?_⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simp [i, rootBoxFamily, physicalRootBox, hρ]
  have hIpos : 0 < volume I := hIopen.measure_pos volume hInonempty
  have hsupp : Function.support (profilePhysicalDensity profile ε) = (Set.univ : Set (ℝ × ℝ)) := by
    ext z
    simp [Function.mem_support, ne_of_gt (profilePhysicalDensity_pos profile ε z)]
  have hnonneg : 0 ≤ profilePhysicalDensity profile ε :=
    fun z => (profilePhysicalDensity_pos profile ε z).le
  have hint : IntegrableOn (profilePhysicalDensity profile ε) I volume := by
    have h := (integrable_profileClassDensity profile ε).const_mul
      (standardGaussianNormalizingConstant 2)
    have heq : profilePhysicalDensity profile ε =
        fun z => standardGaussianNormalizingConstant 2 *
          profileClassDensity profile ε z := by
      funext z
      exact normalized_density_eq_classDensity profile ε z
    rw [heq]
    exact h.integrableOn
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hint).2
  simpa [rootUnionPhysicalMass, I, hsupp] using hpos (by simpa [hsupp] using hIpos)

#print axioms VPSP.N3ProfileRootUnionPositiveMass20260927.rootUnionPhysicalMass_pos

end
end VPSP.N3ProfileRootUnionPositiveMass20260927
