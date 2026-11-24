import Mathlib

/-!
# Static weak-PDE nonuniqueness obstruction (G3-1)

This is a deliberately small object-level countermodel.  On a two-point
probability space, the constant (linear-test) weak pairing only sees the mean
velocity.  The zero velocity and a balanced `(+1,-1)` velocity therefore
satisfy the same static weak identity, while the velocity fields are different.
Consequently, a weak identity tested only through this pairing cannot identify
the conditional velocity.  This does not assert nonuniqueness for the full
NSR-S PDE; it isolates the missing separating-test/source-identification
hypothesis in G3-1.
-/
namespace VPSP.P3G3_1StaticWeakNonuniqueness

noncomputable section

def uniformMean (f : Bool → ℝ) : ℝ := (f false + f true) / 2

def zeroVelocity : Bool → ℝ := fun _ => 0

def balancedVelocity : Bool → ℝ := fun b => if b then 1 else -1

/-- The static weak identity associated with the constant derivative test. -/
def staticWeakIdentity (v : Bool → ℝ) : Prop := uniformMean v = 0

theorem zeroVelocity_satisfies : staticWeakIdentity zeroVelocity := by
  unfold staticWeakIdentity uniformMean zeroVelocity
  norm_num

theorem balancedVelocity_satisfies : staticWeakIdentity balancedVelocity := by
  unfold staticWeakIdentity uniformMean balancedVelocity
  norm_num

theorem velocities_are_distinct : ∃ b : Bool, zeroVelocity b ≠ balancedVelocity b := by
  refine ⟨false, ?_⟩
  norm_num [zeroVelocity, balancedVelocity]

theorem weak_identity_does_not_identify_velocity :
    staticWeakIdentity zeroVelocity ∧ staticWeakIdentity balancedVelocity ∧
      (∃ b : Bool, zeroVelocity b ≠ balancedVelocity b) := by
  exact ⟨zeroVelocity_satisfies, balancedVelocity_satisfies, velocities_are_distinct⟩

end
end VPSP.P3G3_1StaticWeakNonuniqueness

#print axioms VPSP.P3G3_1StaticWeakNonuniqueness.zeroVelocity_satisfies
#print axioms VPSP.P3G3_1StaticWeakNonuniqueness.balancedVelocity_satisfies
#print axioms VPSP.P3G3_1StaticWeakNonuniqueness.weak_identity_does_not_identify_velocity
