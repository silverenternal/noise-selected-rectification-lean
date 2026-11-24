import Mathlib

/-! An abstract countermodel to inferring a common source radius from
pointwise open sources and periodic forward-map formulas.  This does not
assert anything negative about the literal periodic canonical region. -/

namespace VPSP.N2PeriodicIsolatedSourceCountermodel20260927

open Set Metric

noncomputable section

/-- Each isolated component has a positive canonical-grid source radius. -/
def sourceRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def source (n : ℕ) : Set (ℕ × ℝ) :=
  {n} ×ˢ Metric.ball (0 : ℝ) (sourceRadius n)

def region : Set (ℕ × ℝ) := ⋃ n, source n

theorem sourceRadius_pos (n : ℕ) : 0 < sourceRadius n := by
  unfold sourceRadius
  positivity

theorem source_open (n : ℕ) : IsOpen (source n) := by
  exact (isOpen_discrete {n}).prod Metric.isOpen_ball

theorem source_contains_root (n : ℕ) : (n, (0 : ℝ)) ∈ source n := by
  exact ⟨rfl, Metric.mem_ball_self (sourceRadius_pos n)⟩

theorem region_open : IsOpen region := by
  unfold region
  exact isOpen_iUnion source_open

theorem mem_region_iff (z : ℕ × ℝ) :
    z ∈ region ↔ |z.2| < sourceRadius z.1 := by
  constructor
  · intro hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨heq, hz⟩ := hn
    subst n
    simpa [Metric.mem_ball, Real.dist_eq] using hz
  · intro hz
    refine mem_iUnion.mpr ⟨z.1, ?_⟩
    exact ⟨rfl, by simpa [Metric.mem_ball, Real.dist_eq] using hz⟩

/-- The forward map is the identity on each real fibre, so every component
has one isolated zero and a global identity inverse chart. -/
def periodicForward (z : ℕ × ℝ) : ℝ := z.2

theorem periodicForward_zero_iff (z : ℕ × ℝ) :
    periodicForward z = 0 ↔ z = (z.1, 0) := by
  cases z
  simp [periodicForward]

theorem periodicForward_fibre_injective (n : ℕ) :
    Function.Injective (fun y : ℝ => periodicForward (n, y)) := by
  intro y y' h
  exact h

theorem periodicForward_shift (k n : ℕ) (y : ℝ) :
    periodicForward (n + k, y) = periodicForward (n, y) := rfl

/-- The open union of the actual shrinking grid sources has no common
root-centred ball, even though every root has its own positive source. -/
theorem no_uniform_root_ball (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ¬ Metric.ball (n, (0 : ℝ)) r ⊆ region := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  refine ⟨n, ?_⟩
  intro hsubset
  have hp : (n, r / 2) ∈ Metric.ball (n, (0 : ℝ)) r := by
    change dist (n, r / 2) (n, (0 : ℝ)) < r
    simp [Prod.dist_eq, abs_of_pos hr]
    linarith
  have hpr := (mem_region_iff (n, r / 2)).mp (hsubset hp)
  change |r / 2| < 1 / ((n : ℝ) + 1) at hpr
  rw [abs_of_pos (by positivity : 0 < r / 2)] at hpr
  exact (not_lt_of_ge hn.le) hpr

#print axioms no_uniform_root_ball

end
end VPSP.N2PeriodicIsolatedSourceCountermodel20260927
