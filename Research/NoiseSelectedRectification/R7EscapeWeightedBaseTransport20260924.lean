import Research.NoiseSelectedRectification.R7TaggedLocalEscapeCOV20260924
import Research.NoiseSelectedRectification.R7FiniteWeightedSquareTransport20260923

/-!
# R7 weighted base-reference escape transport

The checked unweighted square/sign-to-escape CoV transports a density only
when that source density factors through the escape coordinate.  This module
states and proves that exact reusable interface.  It deliberately does not
assert that the actual posterior normal marginal has the factorization.
-/
namespace VPSP.R7EscapeWeightedBaseTransport20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7TaggedTargetCommonReference20260923
open VPSP.R7FiniteWeightedSquareTransport20260923
open VPSP.R7GlobalLogEscapeCOV20260924
open VPSP.R7TaggedLocalEscapeCOV20260924
noncomputable section

/-- A source density is admissible for the base escape CoV precisely when it
is a measurable function of the escape coordinate on the named reference. -/
structure FactorsThroughEscape (A : ℝ) (w : (ℝ × ℝ) → ENNReal) where
  density : EscapeSign × ℝ → ENNReal
  measurable_density : Measurable density
  source_eq : w = density ∘ escapeBaseMap A

/-- The base CoV transports any measurable target density pulled back through
`escapeBaseMap`. -/
theorem map_escapeBase_withDensity_pullback
    (A : ℝ) (hA : 0 < A) (density : EscapeSign × ℝ → ENNReal)
    (hdensity : Measurable density) :
    Measure.map (escapeBaseMap A)
      (r7TaggedSquareSignReference.withDensity (density ∘ escapeBaseMap A)) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity density := by
  change Measure.map (escapeBaseMap A)
      (r7TaggedSquareSignReference.withDensity (fun x => density (escapeBaseMap A x))) = _
  rw [map_withDensity_comp r7TaggedSquareSignReference (escapeBaseMap A) density
    (measurable_escapeBaseMap A) hdensity]
  exact congrArg (fun m : Measure (EscapeSign × ℝ) => m.withDensity density)
    (global A hA)

/-- The factorization formulation packages the exact premise required by the
pullback theorem. -/
theorem map_escapeBase_withDensity_of_factorsThrough
    (A : ℝ) (hA : 0 < A) (w : (ℝ × ℝ) → ENNReal)
    (h : FactorsThroughEscape A w) :
    Measure.map (escapeBaseMap A) (r7TaggedSquareSignReference.withDensity w) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity h.density := by
  rcases h with ⟨density, hdensity, hsource⟩
  subst w
  exact map_escapeBase_withDensity_pullback A hA density hdensity

/-- An almost-everywhere version is the appropriate interface when a source
coordinate has an isolated null fibre. -/
structure AEFactorsThroughEscape (A : ℝ) (w : (ℝ × ℝ) → ENNReal) where
  density : EscapeSign × ℝ → ENNReal
  measurable_density : Measurable density
  source_ae : w =ᵐ[r7TaggedSquareSignReference] density ∘ escapeBaseMap A

/-- The weighted base CoV only needs factorization almost everywhere for its
actual source reference. -/
theorem map_escapeBase_withDensity_of_aeFactorsThrough
    (A : ℝ) (hA : 0 < A) (w : (ℝ × ℝ) → ENNReal)
    (h : AEFactorsThroughEscape A w) :
    Measure.map (escapeBaseMap A) (r7TaggedSquareSignReference.withDensity w) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity h.density := by
  rw [MeasureTheory.withDensity_congr_ae h.source_ae]
  exact map_escapeBase_withDensity_pullback A hA h.density h.measurable_density

/-- The Fubini-produced normal marginal reaches an escape-reference density
only after proving this factorization datum.  This theorem makes that premise
literal, rather than silently treating a density in square/sign coordinates as
one in escape coordinates. -/
theorem escapeProjected_withDensity_of_normalMarginal_factorsThrough
    (A : ℝ) (hA : 0 < A) (ρ : ((ℝ × ℝ) × ℝ) → ENNReal) (hρ : Measurable ρ)
    (hfactor : FactorsThroughEscape A (taggedNormalMarginal ρ)) :
    escapeProjected A (r7TaggedTargetReference.withDensity ρ) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).withDensity
        hfactor.density := by
  rw [escapeProjected_taggedReference_withDensity_eq_map_normalMarginal A ρ hρ]
  exact map_escapeBase_withDensity_of_factorsThrough A hA _ hfactor

end
end VPSP.R7EscapeWeightedBaseTransport20260924

#print axioms VPSP.R7EscapeWeightedBaseTransport20260924.map_escapeBase_withDensity_pullback
#print axioms VPSP.R7EscapeWeightedBaseTransport20260924.map_escapeBase_withDensity_of_factorsThrough
#print axioms VPSP.R7EscapeWeightedBaseTransport20260924.map_escapeBase_withDensity_of_aeFactorsThrough
#print axioms VPSP.R7EscapeWeightedBaseTransport20260924.escapeProjected_withDensity_of_normalMarginal_factorsThrough
