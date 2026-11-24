import Research.NoiseSelectedRectification.G2_2AffineCanonicalCertificateSourceTransport20260924

/-!
The actual affine IFT source is produced by `Classical.choose` from a local
open-neighbourhood existence theorem.  This elementary countermodel isolates
the missing *source-ball transport* information: a family of bona fide open
sources can contain every centre and use the same identity chart, yet fail
transport of one fixed reciprocal-grid ball along the noncompact sheet.
It does not identify these abstract sources with the actual Mathlib choice.
-/

namespace VPSP.N2AffineOpaqueSourceTransportCountermodel20260926

open Set Metric

noncomputable section

/-- A permissible pointwise shrinking source for the identity coordinate. -/
def shrinkingIdentitySource (q : ℝ) : Set ℝ :=
  Metric.ball q (1 / (|q| + 1))

theorem isOpen_shrinkingIdentitySource (q : ℝ) :
    IsOpen (shrinkingIdentitySource q) := isOpen_ball

theorem center_mem_shrinkingIdentitySource (q : ℝ) :
    q ∈ shrinkingIdentitySource q := by
  unfold shrinkingIdentitySource
  exact Metric.mem_ball_self (by positivity)

/-- At the origin, a half-unit reciprocal-grid ball is contained in the
selected source. -/
theorem halfBall_subset_originSource :
    Metric.ball (0 : ℝ) (1 / 2) ⊆ shrinkingIdentitySource 0 := by
  intro z hz
  change z ∈ Metric.ball (0 : ℝ) (1 / (|(0 : ℝ)| + 1))
  have hr : (1 / 2 : ℝ) ≤ 1 / (|(0 : ℝ)| + 1) := by norm_num
  exact Metric.ball_subset_ball hr hz

/-- The same half-unit ball is *not* inside the source after translation by
two: the chosen source radius has shrunk from one to one third. -/
theorem halfBall_not_subset_translatedSource :
    ¬ Metric.ball (2 : ℝ) (1 / 2) ⊆ shrinkingIdentitySource 2 := by
  intro hsub
  have hz : (2 + 2 / 5 : ℝ) ∈ Metric.ball (2 : ℝ) (1 / 2) := by
    simp [Metric.mem_ball]
    norm_num
  have hbad := hsub hz
  change (2 + 2 / 5 : ℝ) ∈ Metric.ball (2 : ℝ)
    (1 / (|(2 : ℝ)| + 1)) at hbad
  simp [Metric.mem_ball] at hbad
  norm_num at hbad

/-- Pointwise openness, centre membership, and an identity coordinate do
not entail horizontal transport of the *actual selected source ball*. -/
theorem pointwise_identity_sources_do_not_force_ball_transport :
    (∀ q : ℝ, IsOpen (shrinkingIdentitySource q) ∧
      q ∈ shrinkingIdentitySource q) ∧
    ¬ (∀ q a : ℝ,
      Metric.ball q (1 / 2) ⊆ shrinkingIdentitySource q →
      Metric.ball (q + a) (1 / 2) ⊆ shrinkingIdentitySource (q + a)) := by
  constructor
  · intro q
    exact ⟨isOpen_shrinkingIdentitySource q,
      center_mem_shrinkingIdentitySource q⟩
  · intro htransport
    have h := htransport 0 2 halfBall_subset_originSource
    simp only [zero_add] at h
    exact halfBall_not_subset_translatedSource h

end
end VPSP.N2AffineOpaqueSourceTransportCountermodel20260926

#print axioms VPSP.N2AffineOpaqueSourceTransportCountermodel20260926.pointwise_identity_sources_do_not_force_ball_transport
