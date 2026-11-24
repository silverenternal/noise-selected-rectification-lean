import Research.NoiseSelectedRectification.G2_3ObservableTailMassObstruction20260919

/-!
# Concrete G2-3 decomposition obstruction

On the compact interval `[0,1]`, the full law can be the Dirac mass at `1`
and the finite head the Dirac mass at `0`, while the named scalar tail mass is
identically zero.  The coordinate observable is unit bounded-Lipschitz and
separates the two laws.  Thus a zero scalar tail label does not imply the
observable tail estimate unless a genuine measure decomposition is supplied.
-/

namespace VPSP.G2_3ConcreteTailDecompositionObstruction20260919

open Filter MeasureTheory Set Topology
open VPSP.P1StratifiedTaggedPosteriorLaw
open VPSP.G2_3ObservableTailMassObstruction20260919

noncomputable section

abbrev Interval01 := Set.Icc (0 : ℝ) 1

def separatingTest : Interval01 → ℝ := fun x => (x : ℝ)

def fullLaw : ℝ → Measure Interval01 := fun _ =>
  Measure.dirac ⟨1, by norm_num⟩

def finiteHead : ℝ → Measure Interval01 := fun _ =>
  Measure.dirac ⟨0, by norm_num⟩

theorem separatingTest_isUnitBoundedLipschitz :
    IsUnitBoundedLipschitz separatingTest := by
  constructor
  · intro x
    change |(x : ℝ)| ≤ 1
    rw [abs_of_nonneg x.2.1]
    exact x.2.2
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x : ℝ) (y : ℝ) ≤ (1 : ℝ) * dist x y
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num

theorem fullLaw_head_observable_gap :
    ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 < |(∫ x, separatingTest x ∂fullLaw epsilon) -
        (∫ x, separatingTest x ∂finiteHead epsilon)| := by
  filter_upwards with epsilon
  simp [fullLaw, finiteHead, separatingTest]

theorem no_zero_scalar_tail_observable_bound :
    ¬ (∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      |(∫ x, separatingTest x ∂fullLaw epsilon) -
        (∫ x, separatingTest x ∂finiteHead epsilon)| ≤ 0) := by
  exact no_observable_bound_from_zero_tail_mass_alone fullLaw finiteHead
    separatingTest separatingTest_isUnitBoundedLipschitz fullLaw_head_observable_gap

end
end VPSP.G2_3ConcreteTailDecompositionObstruction20260919

#print axioms VPSP.G2_3ConcreteTailDecompositionObstruction20260919.no_zero_scalar_tail_observable_bound
