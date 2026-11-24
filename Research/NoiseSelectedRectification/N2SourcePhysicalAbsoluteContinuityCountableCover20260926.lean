import Research.NoiseSelectedRectification.N2SourcePhysicalAbsoluteContinuityComposition20260926

/-!
# Countable covered-cell reconstruction of absolute continuity

A cellwise source-to-physical absolute-continuity certificate is sufficient
for the global gate when the cells cover the whole space.  This is the
precise converse to the empty-cell obstruction: no disjointness or
injectivity is needed, but coverage is essential.
No chart, Hausdorff, coarea, or density transport is inferred.
-/
namespace VPSP.N2SourcePhysicalAbsoluteContinuityCountableCover20260926

open Set MeasureTheory

/-- Covered cells whose restricted physical measures are each
absolutely continuous with respect to the corresponding restricted source
measures imply global physical absolute continuity.  Overlap is allowed;
the proof uses only countable subadditivity through nullity of a countable
union. -/
theorem absolutelyContinuous_of_countable_cover
    {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X)
    (cells : ℕ → Set X)
    (hcover : (⋃ i, cells i) = Set.univ)
    (hlocal : ∀ i, ν.restrict (cells i) ≪ μ.restrict (cells i)) :
    ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hμs
  have hpiece : ∀ i, ν (s ∩ cells i) = 0 := by
    intro i
    have hμpiece : μ (s ∩ cells i) = 0 :=
      measure_mono_null inter_subset_left hμs
    have hlocal_zero : (ν.restrict (cells i)) s = 0 := by
      apply hlocal i
      rw [Measure.restrict_apply hs]
      exact hμpiece
    rw [Measure.restrict_apply hs] at hlocal_zero
    exact hlocal_zero
  have hunion : ν (⋃ i, (s ∩ cells i)) = 0 :=
    measure_iUnion_null hpiece
  apply measure_mono_null
      (show s ⊆ ⋃ i, (s ∩ cells i) by
        intro x hx
        have hxcover : x ∈ ⋃ i, cells i := by
          rw [hcover]
          exact mem_univ x
        rcases mem_iUnion.mp hxcover with ⟨i, hxi⟩
        exact mem_iUnion.mpr ⟨i, ⟨hx, hxi⟩⟩)
      hunion

end VPSP.N2SourcePhysicalAbsoluteContinuityCountableCover20260926

#print axioms VPSP.N2SourcePhysicalAbsoluteContinuityCountableCover20260926.absolutelyContinuous_of_countable_cover
