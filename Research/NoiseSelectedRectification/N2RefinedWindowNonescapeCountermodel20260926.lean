import Research.NoiseSelectedRectification.N2BaseEuclideanAgreementWindow20260926

/-!
# A logical countermodel to uniform nonescape after shrinking base windows

This abstract strip model isolates the step missing from the F-side argument.
The original sources cover a fixed residual strip. Each smaller source is an
open neighbourhood of its zero-fibre base, and all smaller sources together
cover the exact zero fibre. Nevertheless their union contains no fixed
positive residual strip. Thus these three properties alone do not imply the
refined-window nonescape needed before Lindelöf selection.
-/

namespace VPSP.N2RefinedWindowNonescapeCountermodel20260926

open Set

private def oldSource (n : ℕ) : Set (ℕ × ℝ) :=
  {p | p.1 = n ∧ |p.2| < 1}

private def refinedSource (n : ℕ) : Set (ℕ × ℝ) :=
  {p | p.1 = n ∧ |p.2| < 1 / ((n : ℝ) + 1)}

private def zeroFibre : Set (ℕ × ℝ) := {p | p.2 = 0}

private def residualStrip (level : ℝ) : Set (ℕ × ℝ) :=
  {p | |p.2| < level}

theorem refinedSource_isOpen (n : ℕ) : IsOpen (refinedSource n) := by
  unfold refinedSource
  have hindex : IsOpen {p : ℕ × ℝ | p.1 = n} := by
    exact (isOpen_discrete ({n} : Set ℕ)).preimage continuous_fst
  have hvertical : IsOpen {p : ℕ × ℝ | |p.2| < 1 / ((n : ℝ) + 1)} := by
    exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  exact hindex.inter hvertical

theorem refinedSource_contains_base (n : ℕ) :
    (n, (0 : ℝ)) ∈ refinedSource n := by
  constructor
  · rfl
  · simp only [abs_zero]
    positivity

theorem old_sources_cover_fixed_strip :
    residualStrip 1 = ⋃ n, oldSource n := by
  ext p
  constructor
  · intro hp
    exact Set.mem_iUnion.mpr ⟨p.1, rfl, hp⟩
  · intro hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    exact hn.2

theorem refined_sources_cover_zeroFibre :
    zeroFibre ⊆ ⋃ n, refinedSource n := by
  intro p hp
  refine Set.mem_iUnion.mpr ⟨p.1, rfl, ?_⟩
  simp only [zeroFibre, Set.mem_setOf_eq] at hp
  rw [hp, abs_zero]
  positivity

theorem refinedSource_subset_oldSource (n : ℕ) :
    refinedSource n ⊆ oldSource n := by
  intro p hp
  refine ⟨hp.1, lt_of_lt_of_le hp.2 ?_⟩
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
  exact one_div_le_one_div_of_le (by positivity) h |>.trans_eq (one_div_one)

/-- Every positive residual level contains a point inside an old source but
outside every refined window. -/
theorem exists_nearLevel_point_in_oldSource_outside_refined
    {level : ℝ} (hlevel : 0 < level) :
    ∃ p ∈ residualStrip level,
      p ∈ ⋃ n, oldSource n ∧ p ∉ ⋃ n, refinedSource n := by
  let y : ℝ := min level 1 / 2
  have hypos : 0 < y := by dsimp [y]; positivity
  have hylevel : y < level := by
    dsimp [y]
    have hmin : min level 1 ≤ level := min_le_left _ _
    linarith
  have hyone : y < 1 := by
    dsimp [y]
    have hmin : min level 1 ≤ 1 := min_le_right _ _
    linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hypos
  let p : ℕ × ℝ := (n, y)
  have hpstrip : p ∈ residualStrip level := by
    simpa [p, residualStrip, abs_of_pos hypos] using hylevel
  have hpold : p ∈ ⋃ k, oldSource k := by
    rw [← old_sources_cover_fixed_strip]
    simpa [p, residualStrip, abs_of_pos hypos] using hyone
  have hpnot : p ∉ ⋃ k, refinedSource k := by
    intro hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    have hkn : k = n := hk.1.symm
    subst k
    have hy : y < 1 / ((n : ℝ) + 1) := by
      simpa [p, abs_of_pos hypos] using hk.2
    exact (not_lt_of_ge hn.le) hy
  exact ⟨p, hpstrip, hpold, hpnot⟩

theorem no_positive_level_is_covered_by_refined_sources
    {level : ℝ} (hlevel : 0 < level) :
    ¬ residualStrip level ⊆ ⋃ n, refinedSource n := by
  obtain ⟨p, hpstrip, _, hpnot⟩ :=
    exists_nearLevel_point_in_oldSource_outside_refined hlevel
  exact fun hcover => hpnot (hcover hpstrip)

end VPSP.N2RefinedWindowNonescapeCountermodel20260926

#print axioms VPSP.N2RefinedWindowNonescapeCountermodel20260926.no_positive_level_is_covered_by_refined_sources
