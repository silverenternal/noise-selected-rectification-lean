import Research.NoiseSelectedRectification.N1AffineVariableCorrectionNormalizedTransport20260924

/-!
# Probability middleware for the project's algebraic measure normalization

Strictly positive finite total mass is exactly the missing condition which
turns `affineNormalizeMeasure` into a probability measure. The construction is
generic and commutes with measurable pushforward.
-/

namespace VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem affineNormalizeMeasure_univ
    (mu : Measure X) (hpos : 0 < mu Set.univ) (hfinite : mu Set.univ ≠ ∞) :
    affineNormalizeMeasure mu Set.univ = 1 := by
  unfold affineNormalizeMeasure
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite

/-- Positive finite mass makes the literal algebraic normalization a
probability measure. -/
theorem affineNormalizeMeasure_isProbability
    (mu : Measure X) (hpos : 0 < mu Set.univ) (hfinite : mu Set.univ ≠ ∞) :
    IsProbabilityMeasure (affineNormalizeMeasure mu) :=
  ⟨affineNormalizeMeasure_univ mu hpos hfinite⟩

/-- Algebraic normalization commutes with every measurable pushforward. -/
theorem map_affineNormalizeMeasure
    (f : X → Y) (mu : Measure X) (hf : Measurable f) :
    Measure.map f (affineNormalizeMeasure mu) =
      affineNormalizeMeasure (Measure.map f mu) := by
  unfold affineNormalizeMeasure
  rw [Measure.map_smul]
  rw [Measure.map_apply hf MeasurableSet.univ]
  simp only [preimage_univ]

/-- The mapped normalized law is a probability measure under the same source
mass certificates. -/
theorem map_affineNormalizeMeasure_isProbability
    (f : X → Y) (mu : Measure X) (hf : Measurable f)
    (hpos : 0 < mu Set.univ) (hfinite : mu Set.univ ≠ ∞) :
    IsProbabilityMeasure (Measure.map f (affineNormalizeMeasure mu)) := by
  letI : IsProbabilityMeasure (affineNormalizeMeasure mu) :=
    affineNormalizeMeasure_isProbability mu hpos hfinite
  exact Measure.isProbabilityMeasure_map hf.aemeasurable

theorem target_mass_eq_source_mass_of_map_eq
    (f : X → Y) (mu : Measure X) (nu : Measure Y) (hf : Measurable f)
    (hmap : Measure.map f mu = nu) :
    nu Set.univ = mu Set.univ := by
  rw [← hmap, Measure.map_apply hf MeasurableSet.univ]
  simp only [preimage_univ]

theorem target_mass_pos_of_map_eq
    (f : X → Y) (mu : Measure X) (nu : Measure Y) (hf : Measurable f)
    (hmap : Measure.map f mu = nu) (hpos : 0 < mu Set.univ) :
    0 < nu Set.univ := by
  rw [target_mass_eq_source_mass_of_map_eq f mu nu hf hmap]
  exact hpos

theorem target_mass_ne_top_of_map_eq
    (f : X → Y) (mu : Measure X) (nu : Measure Y) (hf : Measurable f)
    (hmap : Measure.map f mu = nu) (hfinite : mu Set.univ ≠ ∞) :
    nu Set.univ ≠ ∞ := by
  rw [target_mass_eq_source_mass_of_map_eq f mu nu hf hmap]
  exact hfinite

/-- Exact COV plus source positive/finite mass makes the normalized target a
probability measure as well. -/
theorem affineNormalizeMeasure_target_isProbability_of_map_eq
    (f : X → Y) (mu : Measure X) (nu : Measure Y) (hf : Measurable f)
    (hmap : Measure.map f mu = nu)
    (hpos : 0 < mu Set.univ) (hfinite : mu Set.univ ≠ ∞) :
    IsProbabilityMeasure (affineNormalizeMeasure nu) := by
  exact affineNormalizeMeasure_isProbability nu
    (target_mass_pos_of_map_eq f mu nu hf hmap hpos)
    (target_mass_ne_top_of_map_eq f mu nu hf hmap hfinite)

/-- The reusable exact-COV package: both normalized laws are probability
measures and the normalized pushforward identity is literal. -/
theorem affineNormalizeMeasure_probability_COV_package
    (f : X → Y) (mu : Measure X) (nu : Measure Y) (hf : Measurable f)
    (hmap : Measure.map f mu = nu)
    (hpos : 0 < mu Set.univ) (hfinite : mu Set.univ ≠ ∞) :
    IsProbabilityMeasure (affineNormalizeMeasure mu) ∧
      IsProbabilityMeasure (affineNormalizeMeasure nu) ∧
      Measure.map f (affineNormalizeMeasure mu) =
        affineNormalizeMeasure nu := by
  refine ⟨affineNormalizeMeasure_isProbability mu hpos hfinite,
    affineNormalizeMeasure_target_isProbability_of_map_eq
      f mu nu hf hmap hpos hfinite, ?_⟩
  rw [map_affineNormalizeMeasure f mu hf, hmap]

end
end VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

#print axioms VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924.affineNormalizeMeasure_isProbability
#print axioms VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924.map_affineNormalizeMeasure
#print axioms VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924.map_affineNormalizeMeasure_isProbability
#print axioms VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924.affineNormalizeMeasure_probability_COV_package
