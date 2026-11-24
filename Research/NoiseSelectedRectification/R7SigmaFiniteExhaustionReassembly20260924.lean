import Research.NoiseSelectedRectification.R7GlobalLogEscapeCOV20260924

/-!
# R7 countable-exhaustion reassembly middleware

A compatible family of *restricted measure equalities* on a countable,
measurable target exhaustion determines a global pushforward equality.  This
is the exact reassembly interface needed after a local finite-window CoV.

Finiteness (and therefore sigma-finiteness) is deliberately absent from the
reassembly theorem: it is not what makes the conclusion valid.  Finiteness
may be needed to prove each local CoV, whereas reassembly needs literal
restricted equality and exhaustive coverage.  The R7 specialization records
precisely the still-missing local Jacobian interface; it constructs no such
family from the existing finite branch transports.
-/

namespace VPSP.R7SigmaFiniteExhaustionReassembly20260924

open MeasureTheory Set
open scoped ENNReal
open VPSP.R7ConventionalEscapeCoordinateReference20260924
open VPSP.R7EscapeBranchJacobian20260924
open VPSP.R7EscapeNormalMarginalFubini20260924
open VPSP.R7FiniteTaggedSquareMap20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7GlobalLogEscapeCOV20260924
noncomputable section

/-- Reassemble a global pushforward from compatible local target-window
identities.  `hlocal` must be equality of measures after restriction, not only
an equality of masses or of informal coordinate formulae. -/
theorem map_eq_of_countable_target_exhaustion
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (ν : Measure β) (W : ℕ → Set β)
    (hf : Measurable f) (hW : ∀ n, MeasurableSet (W n))
    (hcover : ⋃ n, W n = Set.univ)
    (hlocal : ∀ n, Measure.map f (μ.restrict (f ⁻¹' W n)) = ν.restrict (W n)) :
    Measure.map f μ = ν := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro n
  rw [Measure.restrict_map hf (hW n)]
  exact hlocal n

/-- Reassemble equality on a carrier rather than all of `univ`.  The two
support equations are essential: windows that cover only `C` give no
information about either measure on `Cᶜ`. -/
theorem map_eq_of_countable_target_carrier_exhaustion
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (μ : Measure α) (ν : Measure β) (C : Set β) (W : ℕ → Set β)
    (hf : Measurable f) (hW : ∀ n, MeasurableSet (W n))
    (hcover : ⋃ n, W n = C)
    (hmap_support : (Measure.map f μ).restrict C = Measure.map f μ)
    (hν_support : ν.restrict C = ν)
    (hlocal : ∀ n, Measure.map f (μ.restrict (f ⁻¹' W n)) = ν.restrict (W n)) :
    Measure.map f μ = ν := by
  rw [← hmap_support, ← hν_support]
  rw [← hcover]
  exact (Measure.restrict_iUnion_congr).mpr (fun n => by
    rw [Measure.restrict_map hf (hW n)]
    exact hlocal n)

/-- Countable half-open windows which exhaust the strictly positive escape
coordinate.  They avoid the omitted zero fibre at every stage. -/
def positiveEscapeWindow (n : ℕ) : Set (EscapeSign × ℝ) :=
  Set.univ ×ˢ Set.Ioc (0 : ℝ) (n : ℝ)

lemma measurableSet_positiveEscapeWindow (n : ℕ) :
    MeasurableSet (positiveEscapeWindow n) :=
  (MeasurableSet.univ : MeasurableSet (Set.univ : Set EscapeSign)).prod measurableSet_Ioc

lemma iUnion_positiveEscapeWindow :
    ⋃ n : ℕ, positiveEscapeWindow n = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  ext z
  simp only [Set.mem_iUnion, positiveEscapeWindow, Set.mem_prod, Set.mem_univ,
    true_and, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨n, hy, _⟩
    exact hy
  · intro hy
    obtain ⟨n, hn⟩ := exists_nat_ge z.2
    exact ⟨n, hy, hn⟩

/-- The candidate target is already supported on the positive escape carrier.
Unlike the source support statement, this follows directly from the definition
of `escapePositiveReference`. -/
lemma escapeCandidate_positive_support (A : ℝ) :
    (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      escapePositiveReference.withDensity (escapeSquareLogDensity A) := by
  rw [restrict_withDensity measurableSet_escapePositive]
  congr 1
  rw [escapePositiveReference, Measure.restrict_restrict measurableSet_escapePositive]
  simp

/-- Away from the single square source point zero, the actual R7 base map
lands in the strictly positive escape carrier. -/
lemma squareSign_preimage_positiveEscapeCarrier {A : ℝ} (hA : 0 < A) :
    (escapeBaseMap A ∘ squareSignMap) ⁻¹'
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
  ext x
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_univ,
    true_and, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
  change 0 < escapeScalar A (squareMap x) ↔ x ≠ 0
  simp only [squareMap]
  constructor
  · intro hp hx0
    subst x
    norm_num [escapeScalar] at hp
  · intro hx
    apply escapeScalar_pos hA
    positivity

/-- The actual square/sign reference has positive escape support.  This adds
the nonnegative-square fact to the earlier isolated zero-fibre nullity. -/
theorem actual_squareSign_positive_escape_support {A : ℝ} (hA : 0 < A) :
    (Measure.map (escapeBaseMap A) r7TaggedSquareSignReference).restrict
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      Measure.map (escapeBaseMap A) r7TaggedSquareSignReference := by
  apply Measure.restrict_eq_self_of_ae_mem
  refine (ae_map_iff (measurable_escapeBaseMap A).aemeasurable
    measurableSet_escapePositive).mpr ?_
  unfold r7TaggedSquareSignReference
  have hpre : MeasurableSet {b : ℝ × ℝ | escapeBaseMap A b ∈
      Set.univ ×ˢ Set.Ioi (0 : ℝ)} :=
    (measurable_escapeBaseMap A) measurableSet_escapePositive
  refine (ae_map_iff measurable_squareSignMap.aemeasurable hpre).mpr ?_
  rw [ae_iff]
  change volume {x | ¬ escapeBaseMap A (squareSignMap x) ∈
      Set.univ ×ˢ Set.Ioi (0 : ℝ)} = 0
  rw [show {x | ¬ escapeBaseMap A (squareSignMap x) ∈
      Set.univ ×ˢ Set.Ioi (0 : ℝ)} = ({0} : Set ℝ) by
    ext x
    have hx := Set.ext_iff.mp (squareSign_preimage_positiveEscapeCarrier hA) x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    constructor
    · intro h
      by_contra hne
      exact h (hx.mpr hne)
    · intro hzero h
      subst x
      exact (hx.mp h) rfl]
  exact measure_singleton 0

/-- The R7 local interface whose construction remains the logarithmic
Jacobian/CoV obligation.  Naming it prevents finite branch transport from
being confused with the required common-reference equality. -/
structure R7PositiveWindowTransport (A : ℝ) where
  hA : 0 < A
  local_eq : ∀ n : ℕ,
    Measure.map (escapeBaseMap A)
      (Measure.restrict r7TaggedSquareSignReference
        ((escapeBaseMap A) ⁻¹' positiveEscapeWindow n)) =
      (escapePositiveReference.withDensity (escapeSquareLogDensity A)).restrict
        (positiveEscapeWindow n)

/-- A literal family of R7 windowed CoV identities, with the required support
identities, reassembles to the exact whole-half-line base-coordinate equality.
No inhabitant of `R7PositiveWindowTransport` is constructed here. -/
theorem R7PositiveWindowTransport.global_escape_base_cov {A : ℝ}
    (h : R7PositiveWindowTransport A) :
    Measure.map (escapeBaseMap A) r7TaggedSquareSignReference =
      escapePositiveReference.withDensity (escapeSquareLogDensity A) := by
  apply map_eq_of_countable_target_carrier_exhaustion
    (escapeBaseMap A) r7TaggedSquareSignReference
    (escapePositiveReference.withDensity (escapeSquareLogDensity A))
    (Set.univ ×ˢ Set.Ioi (0 : ℝ)) positiveEscapeWindow
  · exact measurable_escapeBaseMap A
  · exact measurableSet_positiveEscapeWindow
  · exact iUnion_positiveEscapeWindow
  · exact actual_squareSign_positive_escape_support h.hA
  · exact escapeCandidate_positive_support A
  · exact h.local_eq

end
end VPSP.R7SigmaFiniteExhaustionReassembly20260924

#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.map_eq_of_countable_target_exhaustion
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.iUnion_positiveEscapeWindow
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.escapeCandidate_positive_support
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.squareSign_preimage_positiveEscapeCarrier
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.actual_squareSign_positive_escape_support
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.map_eq_of_countable_target_carrier_exhaustion
#print axioms VPSP.R7SigmaFiniteExhaustionReassembly20260924.R7PositiveWindowTransport.global_escape_base_cov
