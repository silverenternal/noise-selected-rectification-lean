import Research.NoiseSelectedRectification.G2_3TailMassNormalizationBridge20260919

/-!
# G2-3 head-mass limit forces tail-mass vanishing

This file isolates the sequential normalization step.  A sequence of finite
head measures is assumed dominated by one finite probability law.  If the
head total masses converge to one, then the canonical measure remainder has
total masses converging to zero.  The result is deliberately measure-level:
it does not identify an NSR-S head, nor does it provide the missing domination
or source-to-head construction.
-/

namespace VPSP.G2_3HeadMassLimitTailVanishing20260919

open MeasureTheory Set

noncomputable section

theorem tendsto_canonical_tail_mass_zero_of_head_mass_tendsto_one
    {X : Type*} [MeasurableSpace X]
    (law : Measure X) [IsFiniteMeasure law]
    (head : ℕ → Measure X)
    (hfinite : ∀ n, IsFiniteMeasure (head n))
    (hle : ∀ n, head n ≤ law)
    (hlaw_probability : law Set.univ = 1)
    (hhead : Filter.Tendsto (fun n => (head n) Set.univ) atTop (nhds (1 : ENNReal))) :
    Filter.Tendsto (fun n => (law - head n) Set.univ) atTop (nhds (0 : ENNReal)) := by
  have hmass : ∀ n, (law - head n) Set.univ = 1 - (head n) Set.univ := by
    intro n
    letI : IsFiniteMeasure (head n) := hfinite n
    rw [MeasureTheory.Measure.sub_apply MeasurableSet.univ (hle n), hlaw_probability]
  have hsub :
      Filter.Tendsto (fun n => (1 : ENNReal) - (head n) Set.univ) atTop (nhds ((1 : ENNReal) - 1)) := by
    exact ENNReal.Tendsto.sub tendsto_const_nhds hhead (Or.inl ENNReal.one_ne_top)
  simpa [hmass] using hsub

end
end VPSP.G2_3HeadMassLimitTailVanishing20260919

#print axioms VPSP.G2_3HeadMassLimitTailVanishing20260919.tendsto_canonical_tail_mass_zero_of_head_mass_tendsto_one
