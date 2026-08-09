import Research.NoiseSelectedRectification.RadialTwistPreterminalSourceTailKernel

/-!
# Preterminal zero-refresh radial phase partition

For arbitrary positive twist parameter `kappa`, the zero-refresh radial phase
is `kappa * (|x|² - 4)`.  This file gives a literal half-period partition of
the remote source region.  It is independent of refresh `c`, time, target,
and any finite truncation, so later regular- and caustic-phase estimates can
be attached to one common physical source decomposition.
-/

namespace VPSP.RadialTwistPreterminalPhasePartition

open Set MeasureTheory
open VPSP.GaussianRadialTwist

noncomputable section

/-- The squared-radius width of one zero-refresh half-period. -/
def preterminalPhaseWidth (kappa : ℝ) : ℝ := Real.pi / kappa

/-- The literal `n`th remote half-period cell.  The half-open convention
assigns every physical source point exactly once, including no duplicated
phase boundary. -/
def preterminalRemotePhaseCell (kappa : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | radiusSquared z ∈ Ico
    (4 + (n : ℝ) * preterminalPhaseWidth kappa)
    (4 + ((n : ℝ) + 1) * preterminalPhaseWidth kappa)}

theorem preterminalPhaseWidth_pos {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < preterminalPhaseWidth kappa := by
  unfold preterminalPhaseWidth
  positivity

theorem measurableSet_preterminalRemotePhaseCell (kappa : ℝ) (n : ℕ) :
    MeasurableSet (preterminalRemotePhaseCell kappa n) := by
  have hradius : Continuous radiusSquared := by
    unfold radiusSquared
    fun_prop
  exact measurableSet_Ico.preimage hradius.measurable

/-- Distinct half-period indices have disjoint literal cells. -/
theorem disjoint_preterminalRemotePhaseCell {kappa : ℝ} (hkappa : 0 < kappa)
    {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (preterminalRemotePhaseCell kappa m) (preterminalRemotePhaseCell kappa n) := by
  rw [Set.disjoint_left]
  intro z hzm hzn
  change radiusSquared z ∈ Ico
    (4 + (m : ℝ) * preterminalPhaseWidth kappa)
    (4 + ((m : ℝ) + 1) * preterminalPhaseWidth kappa) at hzm
  change radiusSquared z ∈ Ico
    (4 + (n : ℝ) * preterminalPhaseWidth kappa)
    (4 + ((n : ℝ) + 1) * preterminalPhaseWidth kappa) at hzn
  rcases hzm with ⟨hml, hmu⟩
  rcases hzn with ⟨hnl, hnu⟩
  have hwidth : 0 < preterminalPhaseWidth kappa := preterminalPhaseWidth_pos hkappa
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hstepNat : m + 1 ≤ n := Nat.succ_le_iff.mpr hlt
    have hstep : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hstepNat
    nlinarith
  · have hstepNat : n + 1 ≤ m := Nat.succ_le_iff.mpr hgt
    have hstep : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hstepNat
    nlinarith

theorem pairwise_disjoint_preterminalRemotePhaseCell {kappa : ℝ} (hkappa : 0 < kappa) :
    Pairwise fun m n : ℕ =>
      Disjoint (preterminalRemotePhaseCell kappa m) (preterminalRemotePhaseCell kappa n) := by
  intro m n hmn
  exact disjoint_preterminalRemotePhaseCell hkappa hmn

/-- The countable half-period cells cover the remote region exactly.  This is
an equality of physical sets, not an almost-everywhere cover. -/
theorem iUnion_preterminalRemotePhaseCell {kappa : ℝ} (hkappa : 0 < kappa) :
    (⋃ n : ℕ, preterminalRemotePhaseCell kappa n) =
      {z : ℝ × ℝ | 4 ≤ radiusSquared z} := by
  let h : ℝ := preterminalPhaseWidth kappa
  have hh : 0 < h := by simpa [h] using preterminalPhaseWidth_pos hkappa
  ext z
  constructor
  · intro hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hn⟩
    change 4 ≤ radiusSquared z
    change radiusSquared z ∈ Ico (4 + (n : ℝ) * h)
      (4 + ((n : ℝ) + 1) * h) at hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (by
      rcases hn with ⟨hnlower, _⟩
      nlinarith [mul_nonneg hn0 hh.le])
  · intro hz
    change 4 ≤ radiusSquared z at hz
    let q : ℝ := (radiusSquared z - 4) / h
    let n : ℕ := ⌊q⌋₊
    have hq0 : 0 ≤ q := by
      dsimp [q]
      exact div_nonneg (sub_nonneg.mpr hz) hh.le
    have hfloor_lower : (n : ℝ) ≤ q := by
      dsimp [n]
      exact Nat.floor_le hq0
    have hfloor_upper : q < (n : ℝ) + 1 := by
      dsimp [n]
      exact Nat.lt_floor_add_one q
    have hfactor : h * q = radiusSquared z - 4 := by
      dsimp [q]
      field_simp [ne_of_gt hh]
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    change radiusSquared z ∈ Ico (4 + (n : ℝ) * h)
      (4 + ((n : ℝ) + 1) * h)
    constructor <;> nlinarith

end

end VPSP.RadialTwistPreterminalPhasePartition

#print axioms VPSP.RadialTwistPreterminalPhasePartition.disjoint_preterminalRemotePhaseCell
#print axioms VPSP.RadialTwistPreterminalPhasePartition.iUnion_preterminalRemotePhaseCell
