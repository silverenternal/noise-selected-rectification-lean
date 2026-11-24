import Mathlib

/-!
# N1 global integrability boundary

Compact-cell integrability cannot be reassembled into global integrability
without a summable charge or an equivalent finite-mass estimate.  This module
is a small semantic countermodel for that precise missing N1 premise.  It is
not a claim about an NSR-S stratum, tube, coarea formula, or posterior.
-/

namespace VPSP.N1GlobalAssemblyBoundary20260924

open MeasureTheory Set Metric

/-- A countable family of compact Euclidean cells can carry an integrable
restriction of a fixed density on every member. -/
theorem one_integrableOn_each_integer_centered_compact_cell (n : ℤ) :
    IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (closedBall (n : ℝ) 1) volume := by
  apply integrableOn_const
  · exact (measure_closedBall_lt_top).ne
  · norm_num

/-- Those local facts do not imply integrability on the whole ambient space.
Thus the local result exported by N1 needs a separate countable summability
producer before it can support a global actual-slice statement. -/
theorem one_not_integrableOn_univ :
    ¬ IntegrableOn (fun _ : ℝ => (1 : ℝ)) Set.univ volume := by
  intro h
  rw [integrableOn_univ, integrable_const_iff] at h
  rcases h with hzero | hfinite
  · norm_num at hzero
  · have hlt := hfinite.measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact (lt_irrefl (⊤ : ENNReal)) hlt

end VPSP.N1GlobalAssemblyBoundary20260924

#print axioms VPSP.N1GlobalAssemblyBoundary20260924.one_integrableOn_each_integer_centered_compact_cell
#print axioms VPSP.N1GlobalAssemblyBoundary20260924.one_not_integrableOn_univ
