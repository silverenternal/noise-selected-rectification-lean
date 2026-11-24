import Research.NoiseSelectedRectification.G2_2AffineSheetSelectedSourceUniformityObstruction20260924

/-!
# Open-envelope obstruction to affine canonical nonescape

This file gives a literal affine-residual countermodel to the inference from
an open envelope with pointwise positive zero-fibre neighbourhoods to one
uniform residual near-level.  It does not identify this envelope with the
repository's chosen `canonicalPhysicalRegion`, and therefore does not claim
that the actual affine canonical-nonescape proposition is false.
-/

namespace VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924

open Set Metric Topology

noncomputable section

abbrev CounterPlane := ℝ × ℝ

/-- The same affine residual formula as the sheet calibration, in displayed
product coordinates. -/
def affineCounterResidual (p : CounterPlane) : ℝ := p.2

/-- An open envelope whose vertical thickness decreases along the noncompact
horizontal zero fibre. -/
def shrinkingAffineOpenEnvelope : Set CounterPlane :=
  {p | |p.2| * (|p.1| + 1) < 1}

/-- The shrinking affine envelope is genuinely open. -/
theorem isOpen_shrinkingAffineOpenEnvelope :
    IsOpen shrinkingAffineOpenEnvelope := by
  have hfun : Continuous (fun p : CounterPlane => |p.2| * (|p.1| + 1)) :=
    continuous_snd.abs.mul (continuous_fst.abs.add continuous_const)
  exact isOpen_lt hfun continuous_const

/-- The entire literal affine zero fibre is contained in the envelope. -/
theorem affineCounter_zeroFibre_subset_shrinkingEnvelope :
    {p : CounterPlane | affineCounterResidual p = 0} ⊆
      shrinkingAffineOpenEnvelope := by
  intro p hp
  change |p.2| * (|p.1| + 1) < 1
  change p.2 = 0 at hp
  simp [hp]

/-- Hence every point of the noncompact zero fibre has a positive centred
metric ball inside the same open envelope.  The radius remains pointwise. -/
theorem shrinkingEnvelope_has_pointwise_zeroFibre_balls :
    ∀ s : ℝ, ∃ r : ℝ, 0 < r ∧
      Metric.ball (s, 0) r ⊆ shrinkingAffineOpenEnvelope := by
  intro s
  have hmem : (s, 0) ∈ shrinkingAffineOpenEnvelope := by
    exact affineCounter_zeroFibre_subset_shrinkingEnvelope (by
      simp [affineCounterResidual])
  exact Metric.mem_nhds_iff.mp
    (isOpen_shrinkingAffineOpenEnvelope.mem_nhds hmem)

/-- Despite openness, full zero-fibre coverage, and pointwise positive balls,
there is no positive residual level whose complete affine strip lies in the
envelope. -/
theorem shrinkingEnvelope_has_no_uniform_residual_nearLevel :
    ¬ ∃ level : ℝ, 0 < level ∧ ∀ p : CounterPlane,
      ‖affineCounterResidual p‖ < level →
        p ∈ shrinkingAffineOpenEnvelope := by
  rintro ⟨level, hlevel, hcapture⟩
  let p : CounterPlane := (2 / level, level / 2)
  have hsmall : ‖affineCounterResidual p‖ < level := by
    change |level / 2| < level
    rw [abs_of_pos (div_pos hlevel (by norm_num))]
    linarith
  have hp := hcapture p hsmall
  change |level / 2| * (|2 / level| + 1) < 1 at hp
  rw [abs_of_pos (div_pos hlevel (by norm_num)),
    abs_of_pos (div_pos (by norm_num) hlevel)] at hp
  have hlevel_ne : level ≠ 0 := ne_of_gt hlevel
  have heq : (level / 2) * (2 / level + 1) = 1 + level / 2 := by
    field_simp [hlevel_ne]
  rw [heq] at hp
  linarith

/-- The exact logical package ruled out by the countermodel: all exported
pointwise topological facts may hold while uniform affine nonescape fails. -/
theorem pointwise_open_zeroFibre_coverage_does_not_force_uniform_nonescape :
    IsOpen shrinkingAffineOpenEnvelope ∧
      {p : CounterPlane | affineCounterResidual p = 0} ⊆
        shrinkingAffineOpenEnvelope ∧
      (∀ s : ℝ, ∃ r : ℝ, 0 < r ∧
        Metric.ball (s, 0) r ⊆ shrinkingAffineOpenEnvelope) ∧
      ¬ ∃ level : ℝ, 0 < level ∧ ∀ p : CounterPlane,
        ‖affineCounterResidual p‖ < level →
          p ∈ shrinkingAffineOpenEnvelope :=
  ⟨isOpen_shrinkingAffineOpenEnvelope,
    affineCounter_zeroFibre_subset_shrinkingEnvelope,
    shrinkingEnvelope_has_pointwise_zeroFibre_balls,
    shrinkingEnvelope_has_no_uniform_residual_nearLevel⟩

end

end VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924

#print axioms VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.isOpen_shrinkingAffineOpenEnvelope
#print axioms VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.affineCounter_zeroFibre_subset_shrinkingEnvelope
#print axioms VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.shrinkingEnvelope_has_pointwise_zeroFibre_balls
#print axioms VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.shrinkingEnvelope_has_no_uniform_residual_nearLevel
#print axioms VPSP.G2_2AffineCanonicalNonescapeOpenEnvelopeObstruction20260924.pointwise_open_zeroFibre_coverage_does_not_force_uniform_nonescape
