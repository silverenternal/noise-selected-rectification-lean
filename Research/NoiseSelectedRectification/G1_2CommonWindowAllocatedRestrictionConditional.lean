import Research.NoiseSelectedRectification.P2NSRSFixedSourceWindowImageSubset

/-!
# Conditional common-window bridge for an allocated zero-fibre restriction

The fixed-source common-window lemmas provide an exact image/pullback identity
once an ambient Borel set is known to lie in the witnessed slice image.  They
do not identify an allocated piece with such a Borel set.  This file records
the strongest direct bridge available from those hypotheses: an explicit
certificate that the allocated zero-fibre restriction is a Borel set `B`,
together with `B ⊆ actual '' (coordinate ⁻¹' C)`.  The conclusion then rewrites
that restriction as the actual image of its tangent pullback.

The allocation certificate is intentionally a premise.  No global allocation
or whole-fibre identification is inferred here.
-/

namespace VPSP.P2NSRSFixedSourceWindowImageSubset

open Set Topology MeasureTheory

theorem allocated_zero_restriction_eq_actual_image_pullback_of_common_window
    {T Q X : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : Set Q) [DecidablePred (fun q => q ∈ C)]
    (hC : MeasurableSet C)
    (coordinate : T → Q) (hcoordinate : Continuous coordinate)
    (localInverse fallback : Q → X)
    (hlocal : ContinuousOn localInverse C)
    (hfallback : ContinuousOn fallback Cᶜ)
    (actual : T → X)
    (hactual : ∀ t, coordinate t ∈ C → actual t = localInverse (coordinate t))
    (A Z B : Set X)
    (halloc : A ∩ Z = B)
    (hB : MeasurableSet B)
    (hBsub : B ⊆ actual '' (coordinate ⁻¹' C)) :
    A ∩ Z = actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' B) := by
  have hpull := borel_subset_actualImage_pullback
    (C := C) hC coordinate hcoordinate localInverse fallback hlocal hfallback
    actual hactual B hB hBsub
  rw [halloc]
  exact hpull.2.symm

end VPSP.P2NSRSFixedSourceWindowImageSubset

#print axioms
  VPSP.P2NSRSFixedSourceWindowImageSubset.allocated_zero_restriction_eq_actual_image_pullback_of_common_window
