import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness
import Research.NoiseSelectedRectification.P1StratifiedActualPosteriorLaw

/-!
# Literal periodic tube allocation for the countably mixed witness

This module turns the periodic witness's local geometry into a physical,
countably indexed tube allocation.  The cover is derived from the map's own
residual energy and the elementary nearest-integer/sine estimate; it is not a
`Summable`, overlap, or complement-mass field supplied to an abstract theorem.

Only the geometric allocation and its fixed energy gap are established here.
No Gaussian tail, evidence lower bound, or posterior-law conclusion is made.
-/

namespace VPSP.P1PeriodicMixedCodimensionPhysicalAllocation

open Set MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1StratifiedActualPosteriorLaw

noncomputable section

/-- The full noncompact sheet has one closed vertical half-tube.  The closed
boundary is intentionally assigned to the sheet, so it cannot be counted by
an isolated cell. -/
def periodicSheetTube : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The `n`-th isolated point has a literal open physical box.  The horizontal
radius is less than half the integer spacing, hence distinct boxes are
disjoint without a least-index tie-breaker. -/
def periodicIsolatedTube (n : ℤ) : Set (ℝ × ℝ) :=
  Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4) ×ˢ Ioo (1 / 2 : ℝ) (3 / 2)

/-- A concrete enumeration of the countable isolated family. -/
def periodicIsolatedIndex (i : ℕ) : ℤ := Equiv.intEquivNat.symm i

/-- One physical sheet cell followed by all countably many isolated cells.
The cells are independent of noise: they are the ambient geometric ownership
sets used before any likelihood is integrated. -/
def periodicTubeCell (_epsilon : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => periodicSheetTube
  | i + 1 => periodicIsolatedTube (periodicIsolatedIndex i)

theorem measurableSet_periodicSheetTube : MeasurableSet periodicSheetTube :=
  MeasurableSet.univ.prod measurableSet_Icc

theorem measurableSet_periodicIsolatedTube (n : ℤ) : MeasurableSet (periodicIsolatedTube n) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem measurableSet_periodicTubeCell (epsilon : ℝ) (i : ℕ) :
    MeasurableSet (periodicTubeCell epsilon i) := by
  cases i with
  | zero => exact measurableSet_periodicSheetTube
  | succ i => exact measurableSet_periodicIsolatedTube _

theorem periodicSheetTube_disjoint_isolatedTube (n : ℤ) :
    Disjoint periodicSheetTube (periodicIsolatedTube n) := by
  rw [Set.disjoint_left]
  intro z hzsheet hzisolate
  linarith [hzsheet.2.2, hzisolate.2.1]

theorem periodicIsolatedTube_disjoint {n m : ℤ} (hnm : n ≠ m) :
    Disjoint (periodicIsolatedTube n) (periodicIsolatedTube m) := by
  rw [Set.disjoint_left]
  intro z hzn hzm
  have hcases : n < m ∨ m < n := lt_or_gt_of_ne hnm
  rcases hcases with hnm | hmn
  · have hgap : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hnm)
    linarith [hzn.1.2, hzm.1.1]
  · have hgap : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hmn)
    linarith [hzn.1.1, hzm.1.2]

theorem periodicTubeCell_pairwise_disjoint (epsilon : ℝ) :
    Pairwise (Function.onFun Disjoint (periodicTubeCell epsilon)) := by
  intro i j hij
  change Disjoint (periodicTubeCell epsilon i) (periodicTubeCell epsilon j)
  cases i with
  | zero =>
      cases j with
      | zero => exact False.elim (hij rfl)
      | succ j => exact periodicSheetTube_disjoint_isolatedTube _
  | succ i =>
      cases j with
      | zero => exact (periodicSheetTube_disjoint_isolatedTube _).symm
      | succ j =>
          apply periodicIsolatedTube_disjoint
          intro hnm
          apply hij
          simp only [Nat.succ.injEq]
          exact Equiv.intEquivNat.symm.injective hnm

/-- The physical allocation's literal cemetery is the complement of the
actual countable union, not a caller-provided tail budget. -/
def periodicTubeCemetery (_epsilon : ℝ) : Set (ℝ × ℝ) :=
  (⋃ i : ℕ, periodicTubeCell 0 i)ᶜ

def periodicPhysicalTubeAllocation : PhysicalTubeAllocation (ℝ × ℝ) where
  cell := periodicTubeCell
  cell_measurable := measurableSet_periodicTubeCell
  cell_pairwise_disjoint := periodicTubeCell_pairwise_disjoint
  cemetery := periodicTubeCemetery
  cemetery_eq_compl_iUnion := by
    intro epsilon
    rfl

/-- Any real number lies within one half of an integer.  We use the actual
floor-selected integer so the later periodic sine argument has no choice or
compactness placeholder. -/
theorem exists_integer_abs_sub_le_half (x : ℝ) :
    ∃ n : ℤ, |x - (n : ℝ)| ≤ 1 / 2 := by
  let n : ℤ := ⌊x + 1 / 2⌋
  refine ⟨n, ?_⟩
  have hfloor : (n : ℝ) ≤ x + 1 / 2 := by
    dsimp [n]
    exact Int.floor_le _
  have hlt : x + 1 / 2 < (n : ℝ) + 1 := by
    dsimp [n]
    exact Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

/-- Periodicity around an arbitrary integer with its orientation retained.
Taking absolute values gives the geometry used to locate a low-energy point. -/
theorem periodic_sine_shift (n : ℤ) (x : ℝ) :
    Real.sin (Real.pi * x) =
      ((-1 : ℝ) ^ n) * Real.sin (Real.pi * (x - n)) := by
  have hphase : Real.pi * x = (n : ℝ) * Real.pi + Real.pi * (x - n) := by ring
  rw [hphase, Real.sin_add, Real.sin_int_mul_pi, zero_mul, Real.cos_int_mul_pi]
  simp

theorem abs_periodic_sine_eq_abs_shift (n : ℤ) (x : ℝ) :
    |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - n))| := by
  rw [periodic_sine_shift n x, abs_mul, abs_zpow]
  simp

/-- The elementary lower sine bound on a nearest-integer cell. -/
theorem two_mul_abs_sub_le_abs_periodic_sine {x : ℝ} {n : ℤ}
    (hn : |x - (n : ℝ)| ≤ 1 / 2) :
    2 * |x - (n : ℝ)| ≤ |Real.sin (Real.pi * x)| := by
  have harg : |Real.pi * (x - (n : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  rw [abs_periodic_sine_eq_abs_shift n x]
  calc
    2 * |x - (n : ℝ)| =
        (2 / Real.pi) * (Real.pi * |x - (n : ℝ)|) := by field_simp
    _ ≤ |Real.sin (Real.pi * (x - (n : ℝ)))| := hsin

theorem periodicEnergy_second_abs_le_quarter {z : ℝ × ℝ}
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) :
    |z.2 * (z.2 - 1)| ≤ 1 / 4 := by
  have hsq : (z.2 * (z.2 - 1)) ^ 2 ≤ (1 / 16 : ℝ) := by
    unfold periodicMixedEnergy periodicMixedForward at hz
    nlinarith [sq_nonneg (z.2 * Real.sin (Real.pi * z.1))]
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (z.2 * (z.2 - 1) + 1 / 4),
      sq_nonneg (z.2 * (z.2 - 1) - 1 / 4)]

theorem periodicEnergy_first_abs_le_quarter {z : ℝ × ℝ}
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) :
    |z.2 * Real.sin (Real.pi * z.1)| ≤ 1 / 4 := by
  have hsq : (z.2 * Real.sin (Real.pi * z.1)) ^ 2 ≤ (1 / 16 : ℝ) := by
    unfold periodicMixedEnergy periodicMixedForward at hz
    nlinarith [sq_nonneg (z.2 * (z.2 - 1))]
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (z.2 * Real.sin (Real.pi * z.1) + 1 / 4),
      sq_nonneg (z.2 * Real.sin (Real.pi * z.1) - 1 / 4)]

theorem periodic_vertical_mem_isolated_window_of_lowEnergy_not_sheet {z : ℝ × ℝ}
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) (hnot_sheet : z ∉ periodicSheetTube) :
    z.2 ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have hproduct := periodicEnergy_second_abs_le_quarter hz
  have hnot_interval : ¬ (-(1 / 2 : ℝ) ≤ z.2 ∧ z.2 ≤ 1 / 2) := by
    intro hy
    exact hnot_sheet ⟨Set.mem_univ _, hy⟩
  have hnot_low : ¬ z.2 ≤ -(1 / 2 : ℝ) := by
    intro hy
    have hprod : (3 / 4 : ℝ) ≤ z.2 * (z.2 - 1) := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos
        (by linarith : z.2 + 1 / 2 ≤ 0) (by linarith : z.2 - 3 / 2 ≤ 0)]
    have habs : z.2 * (z.2 - 1) ≤ 1 / 4 := (abs_le.mp hproduct).2
    linarith
  have hbelow : -(1 / 2 : ℝ) ≤ z.2 := le_of_not_ge hnot_low
  have hy_lower : (1 / 2 : ℝ) < z.2 := by
    by_contra h
    exact hnot_interval ⟨hbelow, le_of_not_gt h⟩
  have hnot_high : ¬ (3 / 2 : ℝ) ≤ z.2 := by
    intro hy
    have hprod : (3 / 4 : ℝ) ≤ z.2 * (z.2 - 1) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ z.2 + 1 / 2)
        (by linarith : 0 ≤ z.2 - 3 / 2)]
    have habs : z.2 * (z.2 - 1) ≤ 1 / 4 := (abs_le.mp hproduct).2
    linarith
  exact ⟨hy_lower, lt_of_not_ge hnot_high⟩

theorem abs_sine_lt_half_of_lowEnergy_vertical {x y : ℝ}
    (hy : 1 / 2 < y) (hfirst : |y * Real.sin (Real.pi * x)| ≤ 1 / 4) :
    |Real.sin (Real.pi * x)| < 1 / 2 := by
  have hypos : 0 < y := by linarith
  rw [abs_mul, abs_of_pos hypos] at hfirst
  by_contra h
  have hsin : 1 / 2 ≤ |Real.sin (Real.pi * x)| := le_of_not_gt h
  nlinarith [abs_nonneg (Real.sin (Real.pi * x))]

theorem periodic_lowEnergy_mem_sheet_or_isolatedTube {z : ℝ × ℝ}
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) :
    z ∈ periodicSheetTube ∨ ∃ n : ℤ, z ∈ periodicIsolatedTube n := by
  by_cases hsheet : z ∈ periodicSheetTube
  · exact Or.inl hsheet
  · right
    have hy := periodic_vertical_mem_isolated_window_of_lowEnergy_not_sheet hz hsheet
    obtain ⟨n, hn⟩ := exists_integer_abs_sub_le_half z.1
    refine ⟨n, ?_⟩
    constructor
    · have hfirst := periodicEnergy_first_abs_le_quarter hz
      have hsin_lt : |Real.sin (Real.pi * z.1)| < 1 / 2 :=
        abs_sine_lt_half_of_lowEnergy_vertical hy.1 hfirst
      have hsin_lower := two_mul_abs_sub_le_abs_periodic_sine hn
      have hdist_lt : |z.1 - (n : ℝ)| < 1 / 4 := by
        by_contra h
        have hdist : 1 / 4 ≤ |z.1 - (n : ℝ)| := le_of_not_gt h
        nlinarith
      rw [abs_lt] at hdist_lt
      constructor <;> linarith
    · exact hy

/-- Every literal low-energy point is owned by one physical cell.  This is
the global periodic tube cover needed before any complement likelihood can be
estimated. -/
theorem lowEnergy_mem_periodicAllocatedTubeUnion (z : ℝ × ℝ)
    (hz : periodicMixedEnergy z ≤ (1 / 16 : ℝ)) :
    z ∈ ⋃ i : ℕ, periodicTubeCell 0 i := by
  rcases periodic_lowEnergy_mem_sheet_or_isolatedTube hz with hsheet | ⟨n, hn⟩
  · exact Set.mem_iUnion.2 ⟨0, hsheet⟩
  · let i : ℕ := Equiv.intEquivNat n
    refine Set.mem_iUnion.2 ⟨i + 1, ?_⟩
    change z ∈ periodicIsolatedTube (periodicIsolatedIndex i)
    have hi : periodicIsolatedIndex i = n := by
      simp [periodicIsolatedIndex, i]
    simpa [hi] using hn

/-- The cemetery has a literal residual-energy barrier.  This is a geometric
contrapositive of the proved physical cover, not a prescribed complement
budget. -/
theorem one_sixteenth_le_periodicEnergy_on_periodicTubeCemetery
    {epsilon : ℝ} {z : ℝ × ℝ} (hz : z ∈ periodicTubeCemetery epsilon) :
    (1 / 16 : ℝ) ≤ periodicMixedEnergy z := by
  by_contra h
  have hlow : periodicMixedEnergy z ≤ (1 / 16 : ℝ) := le_of_not_ge h
  have hmem : z ∈ ⋃ i : ℕ, periodicTubeCell 0 i :=
    lowEnergy_mem_periodicAllocatedTubeUnion z hlow
  exact hz hmem

end

#print axioms VPSP.P1PeriodicMixedCodimensionPhysicalAllocation.periodicTubeCell_pairwise_disjoint
#print axioms VPSP.P1PeriodicMixedCodimensionPhysicalAllocation.lowEnergy_mem_periodicAllocatedTubeUnion
#print axioms VPSP.P1PeriodicMixedCodimensionPhysicalAllocation.one_sixteenth_le_periodicEnergy_on_periodicTubeCemetery
