import Research.NoiseSelectedRectification.G2_2AffineSheetTranslationAtom20260923

/-!
# Source-selection naturality obstruction for affine strict-IFT charts

The affine residual and displayed rank-chart coordinate are horizontally
translation equivariant.  The *source* of the registered strict-IFT chart,
however, is selected through `Classical.choose` from an existence theorem for
an open approximating neighbourhood.  The local IFT contract (open source
containing its centre) alone cannot force that selection to commute with
translations.

This file proves that precise logical boundary by a real-line countermodel.
It does not assert that Mathlib's particular strict-IFT choice fails to be
natural, nor that the affine sheet lacks a uniform COV certificate.  It shows
why a proof must use a theorem about that choice, or construct an explicit
uniform source certificate directly.
-/

namespace VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924

open Set Metric

/-- Minimal source-side contract supplied by a local inverse chart. -/
def IsLocalSource (source : ℝ → Set ℝ) : Prop :=
  ∀ x, IsOpen (source x) ∧ x ∈ source x

/-- A valid local source selection whose radii depend on the centre. -/
def nonNaturalLocalSource (x : ℝ) : Set ℝ :=
  Metric.ball x (x ^ 2 + 1)

/-- This selection satisfies the entire minimal topological source contract. -/
theorem nonNaturalLocalSource_isLocal : IsLocalSource nonNaturalLocalSource := by
  intro x
  exact ⟨Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩

/-- Translation of the source at zero has radius one. -/
theorem translate_nonNaturalLocalSource_zero_one :
    (fun y : ℝ => y + 1) '' nonNaturalLocalSource 0 = Metric.ball 1 1 := by
  change (fun y : ℝ => y + 1) '' Metric.ball 0 (0 ^ 2 + 1) = Metric.ball 1 1
  simpa [add_comm] using (Metric.image_ball (1 : ℝ) (0 : ℝ) (1 : ℝ))

/-- The source selected at the translated centre instead has radius two. -/
theorem nonNaturalLocalSource_one :
    nonNaturalLocalSource 1 = Metric.ball 1 2 := by
  norm_num [nonNaturalLocalSource]

/-- Local openness and centre-membership do not imply translation naturality. -/
theorem nonNaturalLocalSource_not_translation_natural :
    ¬ ∀ a x : ℝ,
      (fun y : ℝ => y + a) '' nonNaturalLocalSource x =
        nonNaturalLocalSource (x + a) := by
  intro h
  have heq := h 1 0
  rw [translate_nonNaturalLocalSource_zero_one] at heq
  norm_num at heq
  rw [nonNaturalLocalSource_one] at heq
  have hmem : (5 / 2 : ℝ) ∈ Metric.ball 1 2 := by
    rw [Metric.mem_ball]
    norm_num [Real.dist_eq]
  have hnot : (5 / 2 : ℝ) ∉ Metric.ball 1 1 := by
    rw [Metric.mem_ball]
    norm_num [Real.dist_eq]
  exact hnot (heq.symm ▸ hmem)

/-- Consequently, a theorem whose only source hypotheses are the local
contract cannot derive translation naturality for every admissible selector. -/
theorem localSource_contract_does_not_imply_translation_naturality :
    ∃ source : ℝ → Set ℝ, IsLocalSource source ∧
      ¬ ∀ a x : ℝ, (fun y : ℝ => y + a) '' source x = source (x + a) :=
  ⟨nonNaturalLocalSource, nonNaturalLocalSource_isLocal,
    nonNaturalLocalSource_not_translation_natural⟩

end VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924

#print axioms VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924.nonNaturalLocalSource_isLocal
#print axioms VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924.nonNaturalLocalSource_not_translation_natural
#print axioms VPSP.G2_2StrictIFTSourceSelectionNaturalityObstruction20260924.localSource_contract_does_not_imply_translation_naturality
