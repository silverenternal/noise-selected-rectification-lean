import Research.NoiseSelectedRectification.N1AffineNormalizeMeasureProbabilityMiddleware20260924
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # Countable exact-COV assembly for affine live families -/

namespace VPSP.N1AffineCountableMeasureCOVAssembly20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_sum_eq_sum_of_termwise_COV
    (f : X → Y) (mu : I → Measure X) (nu : I → Measure Y)
    (hf : Measurable f) (hCOV : ∀ i, Measure.map f (mu i) = nu i) :
    Measure.map f (Measure.sum mu) = Measure.sum nu := by
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext i
  exact hCOV i

theorem sum_mass_eq_tsum_mass (mu : I → Measure X) :
    Measure.sum mu Set.univ = ∑' i, mu i Set.univ := by
  exact Measure.sum_apply _ MeasurableSet.univ

theorem sum_mass_pos_of_exists_pos (mu : I → Measure X)
    (hpos : ∃ i, 0 < mu i Set.univ) :
    0 < Measure.sum mu Set.univ := by
  rw [sum_mass_eq_tsum_mass]
  rcases hpos with ⟨i, hi⟩
  exact lt_of_lt_of_le hi (ENNReal.le_tsum i)

theorem sum_mass_ne_top_of_tsum_ne_top (mu : I → Measure X)
    (hfinite : (∑' i, mu i Set.univ) ≠ ∞) :
    Measure.sum mu Set.univ ≠ ∞ := by
  rw [sum_mass_eq_tsum_mass]
  exact hfinite

/-- Literal disjoint supports make distinct family members mutually singular. -/
theorem pairwise_mutuallySingular_of_disjoint_supports
    (mu : I → Measure X) (support : I → Set X)
    (hsupport : ∀ i, mu i (support i)ᶜ = 0)
    (hdisjoint : Pairwise fun i j => Disjoint (support i) (support j)) :
    Pairwise fun i j => Measure.MutuallySingular (mu i) (mu j) := by
  intro i j hij
  apply Measure.MutuallySingular.mk
      (s := (support i)ᶜ) (t := (support j)ᶜ)
      (hsupport i) (hsupport j)
  intro x _hx
  by_cases hxi : x ∈ support i
  · right
    intro hxj
    exact Set.disjoint_left.1 (hdisjoint hij) hxi hxj
  · exact Or.inl hxi

/-- All-pair caller package: exact summed COV, genuine disjoint-component
semantics, positive finite total mass, and normalized probability COV. -/
theorem countable_normalized_probability_COV_package
    (f : X → Y) (mu : I → Measure X) (nu : I → Measure Y)
    (sourceSupport : I → Set X) (targetSupport : I → Set Y)
    (hf : Measurable f)
    (hCOV : ∀ i, Measure.map f (mu i) = nu i)
    (hsourceSupport : ∀ i, mu i (sourceSupport i)ᶜ = 0)
    (htargetSupport : ∀ i, nu i (targetSupport i)ᶜ = 0)
    (hsourceDisjoint : Pairwise fun i j => Disjoint (sourceSupport i) (sourceSupport j))
    (htargetDisjoint : Pairwise fun i j => Disjoint (targetSupport i) (targetSupport j))
    (hpos : ∃ i, 0 < mu i Set.univ)
    (hfinite : (∑' i, mu i Set.univ) ≠ ∞) :
    (Pairwise fun i j => Measure.MutuallySingular (mu i) (mu j)) ∧
    (Pairwise fun i j => Measure.MutuallySingular (nu i) (nu j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (Measure.sum mu)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (Measure.sum nu)) ∧
    Measure.map f (affineNormalizeMeasure (Measure.sum mu)) =
      affineNormalizeMeasure (Measure.sum nu) := by
  have hsum : Measure.map f (Measure.sum mu) = Measure.sum nu :=
    map_sum_eq_sum_of_termwise_COV f mu nu hf hCOV
  have hmassPos := sum_mass_pos_of_exists_pos mu hpos
  have hmassFinite := sum_mass_ne_top_of_tsum_ne_top mu hfinite
  have hpackage := affineNormalizeMeasure_probability_COV_package
    f (Measure.sum mu) (Measure.sum nu) hf hsum hmassPos hmassFinite
  exact ⟨pairwise_mutuallySingular_of_disjoint_supports mu sourceSupport
      hsourceSupport hsourceDisjoint,
    pairwise_mutuallySingular_of_disjoint_supports nu targetSupport
      htargetSupport htargetDisjoint,
    hpackage.1, hpackage.2.1, hpackage.2.2⟩

end
end VPSP.N1AffineCountableMeasureCOVAssembly20260924

#print axioms VPSP.N1AffineCountableMeasureCOVAssembly20260924.map_sum_eq_sum_of_termwise_COV
#print axioms VPSP.N1AffineCountableMeasureCOVAssembly20260924.pairwise_mutuallySingular_of_disjoint_supports
#print axioms VPSP.N1AffineCountableMeasureCOVAssembly20260924.countable_normalized_probability_COV_package
