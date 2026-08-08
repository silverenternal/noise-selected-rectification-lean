import Mathlib

/-!
# A two-parameter limit-order obstruction

Terminal time and vanishing refresh are distinct singular limits.  The
elementary ratio below has different fixed-parameter limits along the two
orders.  It is a regression test against exchanging `t ↑ 1` and `c ↓ 0`
without a joint estimate.  No claim is made that this ratio is the posterior
velocity itself.
-/

namespace VPSP.TwoParameterLimitOrderObstruction

open Filter Set

noncomputable section

/-- A minimal corner profile with refresh parameter `c` and terminal distance
`epsilon = 1-t`. -/
def cornerRatio (c epsilon : ℝ) : ℝ := c / (c + epsilon)

/-- With positive refresh fixed, the terminal limit is one. -/
theorem terminal_limit_at_fixed_positive_refresh {c : ℝ} (hc : 0 < c) :
    Tendsto (fun epsilon : ℝ => cornerRatio c epsilon)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hden : Tendsto (fun epsilon : ℝ => c + epsilon)
      (nhdsWithin 0 (Ioi 0)) (nhds (c + 0)) :=
    tendsto_const_nhds.add (tendsto_id.mono_left inf_le_left)
  have hnum : Tendsto (fun _ : ℝ => c)
      (nhdsWithin 0 (Ioi 0)) (nhds c) := tendsto_const_nhds
  have h := hnum.div hden (by simpa using hc.ne')
  rw [Pi.div_def] at h
  simpa only [cornerRatio, add_zero, div_self hc.ne'] using h

/-- With positive terminal distance fixed, the vanishing-refresh limit is
zero. -/
theorem refresh_limit_at_fixed_positive_terminal_distance
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun c : ℝ => cornerRatio c epsilon)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hden : Tendsto (fun c : ℝ => c + epsilon)
      (nhdsWithin 0 (Ioi 0)) (nhds (0 + epsilon)) :=
    (tendsto_id.mono_left inf_le_left).add tendsto_const_nhds
  have hnum : Tendsto (fun c : ℝ => c)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have h := hnum.div hden (by simpa using hepsilon.ne')
  rw [Pi.div_def] at h
  simpa only [cornerRatio, zero_add, zero_div] using h

/-- Along the positive diagonal, the corner profile is constantly one half. -/
theorem diagonal_limit :
    Tendsto (fun r : ℝ => cornerRatio r r)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2 : ℝ)) := by
  have hconst : Tendsto (fun _ : ℝ => (1 / 2 : ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2 : ℝ)) := tendsto_const_nhds
  apply hconst.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt (show 0 < r from hr)
  symm
  unfold cornerRatio
  field_simp [hr0]
  norm_num

/-- Along the positive parabolic path `epsilon = c^2`, the same corner
profile tends to one. -/
theorem parabolic_limit :
    Tendsto (fun r : ℝ => cornerRatio r (r ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hid : Tendsto (fun r : ℝ => r)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hden : Tendsto (fun r : ℝ => 1 + r)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 + 0)) :=
    tendsto_const_nhds.add hid
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := tendsto_const_nhds
  have hquot := hone.div hden (by norm_num)
  rw [Pi.div_def] at hquot
  have hquot' : Tendsto (fun r : ℝ => 1 / (1 + r))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by simpa using hquot
  apply hquot'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  symm
  unfold cornerRatio
  have hr0 : r ≠ 0 := ne_of_gt (show 0 < r from hr)
  field_simp [hr0]

/-- The two positive paths have distinct certified limits. -/
theorem diagonal_and_parabolic_limit_values_ne : (1 / 2 : ℝ) ≠ 1 := by
  norm_num

/-- There is no path-independent joint limit at the positive corner.  This
turns the two path calculations into an explicit prohibition rather than only
a warning about iterated limits. -/
theorem no_joint_positive_corner_limit : ¬ ∃ L : ℝ,
    Tendsto (fun p : ℝ × ℝ => cornerRatio p.1 p.2)
      (nhdsWithin ((0 : ℝ), (0 : ℝ)) (Ioi 0 ×ˢ Ioi 0)) (nhds L) := by
  rintro ⟨L, hjoint⟩
  let l : Filter ℝ := nhdsWithin 0 (Ioi 0)
  haveI : l.NeBot := by
    dsimp [l]
    exact nhdsGT_neBot 0
  have hid : Tendsto (fun r : ℝ => r) l (nhds 0) := by
    exact tendsto_id.mono_left inf_le_left
  have hdiagPath : Tendsto (fun r : ℝ => (r, r)) l
      (nhdsWithin ((0 : ℝ), (0 : ℝ)) (Ioi 0 ×ˢ Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact hid.prodMk_nhds hid
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨hr, hr⟩
  have hparaPath : Tendsto (fun r : ℝ => (r, r ^ 2)) l
      (nhdsWithin ((0 : ℝ), (0 : ℝ)) (Ioi 0 ×ˢ Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact hid.prodMk_nhds (by simpa using hid.pow 2)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨hr,
        (show 0 < r ^ 2 from sq_pos_of_pos (show 0 < r from hr))⟩
  have hdiagL : Tendsto (fun r : ℝ => cornerRatio r r) l (nhds L) :=
    hjoint.comp hdiagPath
  have hparaL : Tendsto (fun r : ℝ => cornerRatio r (r ^ 2)) l (nhds L) :=
    hjoint.comp hparaPath
  have hLhalf : L = (1 / 2 : ℝ) := tendsto_nhds_unique hdiagL (by
    simpa [l] using diagonal_limit)
  have hLone : L = (1 : ℝ) := tendsto_nhds_unique hparaL (by
    simpa [l] using parabolic_limit)
  norm_num [hLhalf] at hLone

/-- The two certified fixed-parameter limits are genuinely different. -/
theorem certified_iterated_limit_values_ne : (1 : ℝ) ≠ 0 := one_ne_zero

end


end VPSP.TwoParameterLimitOrderObstruction

#print axioms VPSP.TwoParameterLimitOrderObstruction.terminal_limit_at_fixed_positive_refresh
#print axioms VPSP.TwoParameterLimitOrderObstruction.refresh_limit_at_fixed_positive_terminal_distance
#print axioms VPSP.TwoParameterLimitOrderObstruction.diagonal_limit
#print axioms VPSP.TwoParameterLimitOrderObstruction.parabolic_limit
#print axioms VPSP.TwoParameterLimitOrderObstruction.no_joint_positive_corner_limit
#print axioms VPSP.TwoParameterLimitOrderObstruction.certified_iterated_limit_values_ne
