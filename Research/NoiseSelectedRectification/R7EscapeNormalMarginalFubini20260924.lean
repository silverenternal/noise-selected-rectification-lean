import Research.NoiseSelectedRectification.R7ConventionalEscapeCoordinateReference20260924

/-!
# R7 tagged-normal Fubini projection interface

This middleware proves the exact Fubini step which is available from the
project's tagged reference: the square/sign/normal reference is a product of
its square/sign marginal and Lebesgue measure in the retained normal
coordinate.  A measurable density can therefore be marginalized in that
normal coordinate before projecting the square/sign factor to escape
coordinates.

It does **not** identify the resulting base pushforward with the conventional
`count × volume` escape reference.  That identification needs the separate
one-dimensional scale/Jacobian calculation for the square-to-log map.
-/

namespace VPSP.R7EscapeNormalMarginalFubini20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7SelectedRootTaggedCandidateDensity20260923
open VPSP.R7FullPosteriorCoordinateBridge20260923
noncomputable section

/-- Fubini marginalization of a measurable density on a product reference.
The right factor is integrated out and `fst` pushes the resulting law to the
left factor. -/
theorem map_fst_withDensity_prod_normal_marginal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (ρ : α × β → ENNReal) (hρ : Measurable ρ) :
    Measure.map Prod.fst ((μ.prod ν).withDensity ρ) =
      μ.withDensity (fun x => ∫⁻ y, ρ (x, y) ∂ν) := by
  ext s hs
  have hs' : MeasurableSet ((Prod.fst : α × β → α) ⁻¹' s) :=
    hs.preimage measurable_fst
  rw [Measure.map_apply measurable_fst hs, MeasureTheory.withDensity_apply ρ hs']
  rw [MeasureTheory.withDensity_apply _ hs]
  rw [← MeasureTheory.lintegral_indicator hs]
  let g : α × β → ENNReal := ((Prod.fst : α × β → α) ⁻¹' s).indicator ρ
  have hg : Measurable g := hρ.indicator hs'
  rw [show ∫⁻ z in (Prod.fst : α × β → α) ⁻¹' s, ρ z ∂μ.prod ν =
      ∫⁻ z, g z ∂μ.prod ν by
    exact (MeasureTheory.lintegral_indicator hs' ρ).symm]
  rw [MeasureTheory.lintegral_prod g hg.aemeasurable]
  simp only [g, Set.indicator, Set.mem_preimage]
  apply MeasureTheory.lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

/-- The actual R7 tagged reference is product in the normal coordinate.  Its
left factor remains the pushed-forward square/sign reference; no replacement
by Lebesgue/counting reference is made here. -/
noncomputable def r7TaggedSquareSignReference : Measure (ℝ × ℝ) :=
  Measure.map squareSignMap volume

theorem r7TaggedTargetReference_eq_squareSign_prod_volume :
    r7TaggedTargetReference = r7TaggedSquareSignReference.prod volume := by
  unfold r7TaggedTargetReference r7TaggedSquareSignReference squareSignJointMap
  change Measure.map (Prod.map squareSignMap id) (volume.prod volume) = _
  rw [← Measure.map_prod_map volume volume measurable_squareSignMap measurable_id]
  rw [Measure.map_id]

/-- Escape projection restricted to the square/sign factor. -/
def escapeBaseMap (A : ℝ) : (ℝ × ℝ) → EscapeSign × ℝ :=
  fun b => (discreteSign b.2, Real.log (1 + b.1) / A)

lemma measurable_escapeBaseMap (A : ℝ) : Measurable (escapeBaseMap A) := by
  apply Measurable.prodMk
  · exact measurable_discreteSign.comp measurable_snd
  · exact (Real.measurable_log.comp (measurable_const.add measurable_fst)).div measurable_const

lemma escapeMap_eq_escapeBaseMap_comp_fst (A : ℝ) :
    escapeMap A = escapeBaseMap A ∘ Prod.fst := rfl

/-- The normal marginal of a tagged-coordinate density. -/
noncomputable def taggedNormalMarginal (ρ : ((ℝ × ℝ) × ℝ) → ENNReal) :
    (ℝ × ℝ) → ENNReal :=
  fun b => ∫⁻ u, ρ (b, u) ∂volume

/-- Exact Fubini/disintegration interface available for every measurable R7
 tagged density: first integrate out the normal coordinate, then apply the
 measurable square/sign-to-escape map.  The output is deliberately expressed
 over the actual square/sign reference, not `escapeReference`. -/
theorem escapeProjected_taggedReference_withDensity_eq_map_normalMarginal
    (A : ℝ) (ρ : ((ℝ × ℝ) × ℝ) → ENNReal) (hρ : Measurable ρ) :
    escapeProjected A (r7TaggedTargetReference.withDensity ρ) =
      Measure.map (escapeBaseMap A)
        (r7TaggedSquareSignReference.withDensity (taggedNormalMarginal ρ)) := by
  rw [r7TaggedTargetReference_eq_squareSign_prod_volume]
  unfold escapeProjected taggedNormalMarginal
  rw [show escapeMap A = escapeBaseMap A ∘ Prod.fst from escapeMap_eq_escapeBaseMap_comp_fst A]
  rw [← Measure.map_map (measurable_escapeBaseMap A) measurable_fst]
  rw [map_fst_withDensity_prod_normal_marginal r7TaggedSquareSignReference volume ρ hρ]

/-- Specialization to the actual normalized full R7 tagged law.  The result
is still a measure pushed from the square/sign marginal; it is not yet a
conventional escape-reference density. -/
theorem escapeProjected_normalizedFullTagged_eq_map_D_normalMarginal
    (L beta A : ℝ) :
    escapeProjected A (r7NormalizedFullTaggedTargetMeasure L beta) =
      Measure.map (escapeBaseMap A)
        (r7TaggedSquareSignReference.withDensity
          (taggedNormalMarginal (D L beta))) := by
  rw [full]
  exact escapeProjected_taggedReference_withDensity_eq_map_normalMarginal
    A (D L beta) (measD L beta)

end
end VPSP.R7EscapeNormalMarginalFubini20260924

#print axioms VPSP.R7EscapeNormalMarginalFubini20260924.map_fst_withDensity_prod_normal_marginal
#print axioms VPSP.R7EscapeNormalMarginalFubini20260924.r7TaggedTargetReference_eq_squareSign_prod_volume
#print axioms VPSP.R7EscapeNormalMarginalFubini20260924.measurable_escapeBaseMap
#print axioms VPSP.R7EscapeNormalMarginalFubini20260924.escapeProjected_taggedReference_withDensity_eq_map_normalMarginal
#print axioms VPSP.R7EscapeNormalMarginalFubini20260924.escapeProjected_normalizedFullTagged_eq_map_D_normalMarginal
