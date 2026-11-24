import Research.NoiseSelectedRectification.R7SigmaFiniteExhaustionReassembly20260924

/-!
# R7 positive-window endpoint audit

This module checks the exact set interface between the literal positive escape
windows and the older finite branch transport theorems.  On the actual
positive square-coordinate branch, `Bool × Ioc 0 c` pulls back to
`Ioc 0 (exp (A*c)-1)`.  Consequently no one old theorem, whose required
square window is an `Icc a b` with `0 < a`, can instantiate even one literal
positive escape window: the new window has an open endpoint at zero.

This is an endpoint/interface audit only.  It proves neither the local
restricted measure equality nor an impossibility result for a new CoV proof:
the Mathlib Jacobian theorem can in principle handle open measurable sets,
but it must be combined with the pre-existing square Jacobian density and the
two discrete sign branches.
-/

namespace VPSP.R7PositiveWindowTransportEndpointAudit20260924

open MeasureTheory Set
open VPSP.R7EscapeBranchJacobian20260924
open VPSP.R7GlobalLogEscapeCOV20260924
noncomputable section

/-- On the positive square-coordinate branch, the scalar pullback of an open-
left escape window is precisely an open-left square window. -/
lemma escapeScalar_positive_preimage_Ioc_eq (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    Ioi (0 : ℝ) ∩ (escapeScalar A) ⁻¹' Ioc 0 c = Ioc 0 (unescapeScalar A c) := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨ht0, _, htc⟩
    have ht : t ∈ Ioi (0 : ℝ) := ht0
    have hu : unescapeScalar A c ∈ Ioi (0 : ℝ) := unescapeScalar_pos hA hc
    exact ⟨ht0, ((escapeScalar_strictMonoOn hA).le_iff_le ht hu).mp
      (by simpa [escapeScalar_unescape A c (ne_of_gt hA)] using htc)⟩
  · rintro ⟨ht0, htu⟩
    have ht : t ∈ Ioi (0 : ℝ) := ht0
    have hu : unescapeScalar A c ∈ Ioi (0 : ℝ) := unescapeScalar_pos hA hc
    refine ⟨ht0, escapeScalar_pos hA ht0, ?_⟩
    rw [← escapeScalar_unescape A c (ne_of_gt hA)]
    exact ((escapeScalar_strictMonoOn hA).le_iff_le ht hu).mpr htu

/-- No literal positive escape window can be represented by a single old
finite branch window `Icc a b` having its mandated strictly positive lower
endpoint.  Thus direct application of either existing finite branch transport
is ill-typed at the set argument, before any measure equality is attempted. -/
lemma positive_window_positive_branch_not_Icc (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ¬ ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (Ioi (0 : ℝ) ∩ (escapeScalar A) ⁻¹' Ioc 0 c) = Icc a b := by
  rintro ⟨a, b, ha, hab, heq⟩
  have hu : 0 < unescapeScalar A c := unescapeScalar_pos hA hc
  have hUmem : unescapeScalar A c ∈ Ioi (0 : ℝ) ∩ (escapeScalar A) ⁻¹' Ioc 0 c := by
    rw [escapeScalar_positive_preimage_Ioc_eq A c hA hc]
    exact ⟨hu, le_rfl⟩
  have haU : a ≤ unescapeScalar A c := by
    have hh := Set.ext_iff.mp heq (unescapeScalar A c)
    exact (hh.mp hUmem).1
  let y := escapeScalar A a / 2
  have hEa : 0 < escapeScalar A a := escapeScalar_pos hA ha
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hylt : y < escapeScalar A a := by dsimp [y]; linarith
  have hyc : y ≤ c := by
    have hEa_le : escapeScalar A a ≤ c := by
      rw [← escapeScalar_unescape A c (ne_of_gt hA)]
      exact ((escapeScalar_strictMonoOn hA).le_iff_le ha
        (unescapeScalar_pos hA hc)).mpr haU
    dsimp [y]
    linarith
  have hty : unescapeScalar A y ∈ Ioi (0 : ℝ) ∩ (escapeScalar A) ⁻¹' Ioc 0 c := by
    rw [escapeScalar_positive_preimage_Ioc_eq A c hA hc]
    constructor
    · exact unescapeScalar_pos hA hy0
    · rw [← (escapeScalar_strictMonoOn hA).le_iff_le
        (unescapeScalar_pos hA hy0) (unescapeScalar_pos hA hc),
        escapeScalar_unescape A y (ne_of_gt hA),
        escapeScalar_unescape A c (ne_of_gt hA)]
      exact hyc
  have hlt : unescapeScalar A y < a := by
    rw [← (escapeScalar_strictMonoOn hA).lt_iff_lt
      (unescapeScalar_pos hA hy0) ha,
      escapeScalar_unescape A y (ne_of_gt hA)]
    exact hylt
  have hmem := Set.ext_iff.mp heq (unescapeScalar A y) |>.mp hty
  linarith [hmem.1]

end
end VPSP.R7PositiveWindowTransportEndpointAudit20260924

#print axioms VPSP.R7PositiveWindowTransportEndpointAudit20260924.escapeScalar_positive_preimage_Ioc_eq
#print axioms VPSP.R7PositiveWindowTransportEndpointAudit20260924.positive_window_positive_branch_not_Icc
