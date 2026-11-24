import Research.NoiseSelectedRectification.R7LogTailScalarPhaseRootAtoms

/-!
# Critical scalar log-tail: cutoff-root growth atom

For the literal critical scalar phase (`d = 1`, `β = 1/2`), a physical
cutoff root satisfies `T = 2L + log (1+T)`.  The nonnegative logarithmic
correction gives a concrete lower bound.  The final result applies this to
any chosen sequence of physical roots at `L=n`.

This module establishes neither an upper asymptotic for the root nor an
integral or normalizer asymptotic.
-/

namespace VPSP.R7LogTailCriticalRootGrowthAtom

open Filter Set
open VPSP.R7LogTailScalarPhaseRootAtoms

noncomputable section

/-- A nonnegative physical critical root lies above its linear cutoff scale. -/
theorem two_mul_L_le_of_critical_root
    {L T : ℝ} (hT : 0 ≤ T)
    (hroot : scalarLogTailPhase 1 L ((1 : ℝ) / 2) T = 0) :
    2 * L ≤ T := by
  have heq := (scalarLogTailPhase_root_iff (d := (1 : ℝ)) (L := L)
    (beta := (1 : ℝ) / 2) (T := T) one_ne_zero).mp hroot
  have hlog : 0 ≤ Real.log (1 + T) :=
    Real.log_nonneg (by linarith)
  norm_num at heq
  linarith

/-- Hence every physical critical root at the integer cutoff `L=n` diverges.
The theorem works for any selected root sequence; uniqueness is not used here.
-/
theorem tendsto_critical_roots_at_nat_cutoff
    (T : ℕ → ℝ)
    (hT_nonneg : ∀ n, 0 ≤ T n)
    (hroot : ∀ n : ℕ, scalarLogTailPhase 1 (n : ℝ) ((1 : ℝ) / 2) (T n) = 0) :
    Tendsto T atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  refine Filter.eventually_atTop.2 ⟨⌈b / 2⌉₊, ?_⟩
  intro n hn
  have hnreal : b / 2 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mp hn)
  have hlinear : 2 * (n : ℝ) ≤ T n :=
    two_mul_L_le_of_critical_root (hT_nonneg n) (hroot n)
  nlinarith

end

end VPSP.R7LogTailCriticalRootGrowthAtom

#print axioms VPSP.R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root
#print axioms VPSP.R7LogTailCriticalRootGrowthAtom.tendsto_critical_roots_at_nat_cutoff
