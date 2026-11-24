import Research.NoiseSelectedRectification.N2ProfileClassIsolatedAtoms20260927
import Research.NoiseSelectedRectification.P1PeriodicProfileGeometry

/-! Exact countable physical reassembly for the finite-root periodic class. -/

namespace VPSP.N2ProfileRootBoxCountableReassembly20260927

open Set MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P1PeriodicProfileGeometry
open VPSP.N2ProfileClassIsolatedAtoms20260927

noncomputable section

/-- One radius compatible with the global separation, the uniform local
coercivity radius, and the vertical sheet/isolated partition. -/
theorem exists_common_root_box_radius (profile : PeriodicSimpleRootProfile) :
    ∃ ρ σ δ c : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < δ ∧ 0 < c ∧
      ρ < σ / 3 ∧ ρ < δ ∧ ρ < 1 / 4 ∧ 2 * ρ ≤ σ ∧
      (∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
        a ≠ b → σ ≤ |a - b|) ∧
      (∀ r ∈ profile.roots, ∀ n : ℤ, ∀ u : ℝ,
        |u| < δ → c * |u| ≤ |profile.g (profile.periodicRootPoint r n + u)|) := by
  obtain ⟨σ, hσ, hsep⟩ := exists_uniform_root_separation profile
  obtain ⟨δ, c, hδ, hc, hcoercive⟩ :=
    VPSP.N2ProfileClassFGeometry20260927.exists_uniform_periodic_root_coercivity profile
  let ρ := min (σ / 4) (min (δ / 2) (1 / 8))
  refine ⟨ρ, σ, δ, c, ?_, hσ, hδ, hc, ?_, ?_, ?_, ?_, hsep, hcoercive⟩
  · dsimp [ρ]
    positivity
  · dsimp [ρ]
    have h := min_le_left (σ / 4) (min (δ / 2) (1 / 8))
    linarith
  · dsimp [ρ]
    have h := (min_le_right (σ / 4) (min (δ / 2) (1 / 8))).trans
      (min_le_left (δ / 2) (1 / 8))
    linarith
  · dsimp [ρ]
    have h := (min_le_right (σ / 4) (min (δ / 2) (1 / 8))).trans
      (min_le_right (δ / 2) (1 / 8))
    linarith
  · dsimp [ρ]
    have h := min_le_left (σ / 4) (min (δ / 2) (1 / 8))
    linarith

abbrev RootLabel (profile : PeriodicSimpleRootProfile) := profile.roots × ℤ

def rootBoxFamily (profile : PeriodicSimpleRootProfile) (ρ : ℝ)
    (i : RootLabel profile) : Set (ℝ × ℝ) :=
  physicalRootBox (profile.periodicRootPoint i.1.1 i.2) ρ

theorem measurableSet_rootBoxFamily (profile : PeriodicSimpleRootProfile)
    (ρ : ℝ) (i : RootLabel profile) :
    MeasurableSet (rootBoxFamily profile ρ i) := by
  unfold rootBoxFamily physicalRootBox
  exact (measurableSet_lt (by fun_prop : Measurable fun z : ℝ × ℝ =>
    |z.1 - profile.periodicRootPoint i.1.1 i.2|) measurable_const).inter
    (measurableSet_lt (by fun_prop : Measurable fun z : ℝ × ℝ =>
      |z.2 - 1|) measurable_const)

theorem rootBoxFamily_pairwise_disjoint
    (profile : PeriodicSimpleRootProfile) {ρ σ : ℝ}
    (hρ : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|) :
    Pairwise (Function.onFun Disjoint (rootBoxFamily profile ρ)) := by
  intro i j hij
  have hcenter : profile.periodicRootPoint i.1.1 i.2 ≠
      profile.periodicRootPoint j.1.1 j.2 := by
    intro heq
    obtain ⟨hr, hn⟩ := periodicRootPoint_label_injective profile
      i.1.2 j.1.2 heq
    apply hij
    exact Prod.ext (Subtype.ext hr) hn
  apply physicalRootBox_disjoint_of_separation
    (hsep _ _ (profile.periodicRootPoint_mem_repeatedRoots i.1.2 i.2)
      (profile.periodicRootPoint_mem_repeatedRoots j.1.2 j.2) hcenter) hρ

/-- A literal physical union integral equals the sum of its individual root
box integrals, for every globally integrable physical density. -/
theorem hasSum_integral_rootBoxFamily
    (profile : PeriodicSimpleRootProfile) {ρ σ : ℝ}
    (hρ : 2 * ρ ≤ σ)
    (hsep : ∀ a b : ℝ, a ∈ profile.repeatedRoots → b ∈ profile.repeatedRoots →
      a ≠ b → σ ≤ |a - b|)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    HasSum (fun i : RootLabel profile =>
      ∫ z in rootBoxFamily profile ρ i, f z ∂volume)
      (∫ z in ⋃ i : RootLabel profile, rootBoxFamily profile ρ i,
        f z ∂volume) := by
  exact hasSum_integral_iUnion
    (measurableSet_rootBoxFamily profile ρ)
    (rootBoxFamily_pairwise_disjoint profile hρ hsep)
    hf.integrableOn

end
end VPSP.N2ProfileRootBoxCountableReassembly20260927

#print axioms VPSP.N2ProfileRootBoxCountableReassembly20260927.exists_common_root_box_radius
#print axioms VPSP.N2ProfileRootBoxCountableReassembly20260927.hasSum_integral_rootBoxFamily
