import Research.NoiseSelectedRectification.P2NSRSWitnessC2Entry
import Research.NoiseSelectedRectification.P1EscapingPosteriorCounterexample

/-!
# Local C² selector entry for the realised escaping NSR-S witness

The escaping residual is a negative *global* example, not an exception to
the local regularity route.  This module puts it into the same literal
NSR-S skeleton as the positive witnesses and proves the entire local
closed-grid certificate construction.  It deliberately stops there:
`P2NSRSRealisedSharpness` supplies the later nonescape/complexity and
posterior-tightness failure.
-/

namespace VPSP.P2NSRSEscapingWitnessC2Entry

open Set
open VPSP.P1EscapingPosteriorCounterexample
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- Smooth scalar/Euclidean coordinate transport in the one-dimensional
ambient used by the NSR-S skeleton. -/
theorem contDiff_lineToScalar : ContDiff ℝ 2 lineToScalar := by
  unfold lineToScalar
  exact (contDiff_apply ℝ ℝ (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).contDiff

theorem contDiff_scalarToLine : ContDiff ℝ 2 scalarToLine := by
  unfold scalarToLine
  apply ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff).comp
  apply contDiff_pi'
  intro i
  fin_cases i
  change ContDiff ℝ 2 (fun x : ℝ => x)
  exact contDiff_id

theorem scalarToLine_lineToScalar (x : Line) : scalarToLine (lineToScalar x) = x := by
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  ext i
  fin_cases i
  simp [lineToScalar, scalarToLine]

/-- The literal escaping residual transported to the NSR-S Euclidean source
and target spaces. -/
def escapingLineForward (x : Line) : Line :=
  scalarToLine (escapingForward (lineToScalar x))

def escapingLineTarget : Line := scalarToLine 0

def escapingLineStratum (n : ℤ) : Set Line := {scalarToLine (n : ℝ)}

theorem contDiff_escapingLineForward : ContDiff ℝ 2 escapingLineForward := by
  unfold escapingLineForward
  exact contDiff_scalarToLine.comp
    ((contDiff_escapingForward.of_le (by norm_num)).comp contDiff_lineToScalar)

theorem escapingLineForward_eq_target_iff (x : Line) :
    escapingLineForward x = escapingLineTarget ↔ ∃ n : ℤ, x = scalarToLine (n : ℝ) := by
  unfold escapingLineForward escapingLineTarget
  rw [scalarToLine_injective.eq_iff, escapingForward_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← scalarToLine_lineToScalar x, hn]
  · rintro ⟨n, rfl⟩
    exact ⟨n, lineToScalar_scalarToLine _⟩

theorem measurable_escapingLineStratum (n : ℤ) :
    MeasurableSet (escapingLineStratum n) := by
  simpa only [escapingLineStratum] using
    (isClosed_singleton.measurableSet : MeasurableSet {scalarToLine (n : ℝ)})

theorem pairwiseDisjoint_escapingLineStratum :
    ∀ ⦃n k : ℤ⦄, n ≠ k → Disjoint (escapingLineStratum n) (escapingLineStratum k) := by
  intro n k hnk
  refine Set.disjoint_left.2 ?_
  intro x hxn hxk
  change x = scalarToLine (n : ℝ) at hxn
  change x = scalarToLine (k : ℝ) at hxk
  apply hnk
  exact_mod_cast scalarToLine_injective (hxn.symm.trans hxk)

/-- This skeleton has no global posterior, nonescape, or summability field:
those are precisely the conditions the escaping example will fail later. -/
def escapingNSRSSkeleton : NSRSFibreSkeleton 1 1 ℤ where
  forward := escapingLineForward
  target := escapingLineTarget
  stratum := escapingLineStratum
  stratum_measurable := measurable_escapingLineStratum
  strata_pairwise_disjoint := pairwiseDisjoint_escapingLineStratum
  fibre_eq_iUnion := by
    ext x
    rw [Set.mem_setOf_eq, escapingLineForward_eq_target_iff]
    simp only [Set.mem_iUnion, escapingLineStratum]
    constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, hn⟩

/-- The negative witness still satisfies the same local `C²` entry needed by
the closed-grid selector. -/
theorem escaping_hasClosedIntegerTaylorCertificates :
    HasClosedIntegerTaylorCertificates escapingNSRSSkeleton :=
  hasClosedIntegerTaylorCertificates_of_contDiff escapingNSRSSkeleton
    contDiff_escapingLineForward

theorem escaping_closedIntegerTaylorCertificateLayers_measurable :
    ∀ n, MeasurableSet {x |
      IsClosedIntegerTaylorCertificate escapingNSRSSkeleton x n} :=
  hasBorelClosedIntegerTaylorCertificateLayers_of_contDiff escapingNSRSSkeleton
    contDiff_escapingLineForward

theorem measurable_escaping_canonicalClosedTaylorCertificateIndex :
    Measurable (canonicalClosedTaylorCertificateIndex escapingNSRSSkeleton
      escaping_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorCertificateIndex_of_contDiff escapingNSRSSkeleton
    contDiff_escapingLineForward

theorem measurable_escaping_canonicalClosedTaylorWindow :
    Measurable (canonicalClosedTaylorWindow escapingNSRSSkeleton
      escaping_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorWindow_of_contDiff escapingNSRSSkeleton
    contDiff_escapingLineForward

theorem measurable_escaping_canonicalClosedTaylorRemainder :
    Measurable (canonicalClosedTaylorRemainder escapingNSRSSkeleton
      escaping_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorRemainder_of_contDiff escapingNSRSSkeleton
    contDiff_escapingLineForward

end

end VPSP.P2NSRSEscapingWitnessC2Entry

#print axioms
  VPSP.P2NSRSEscapingWitnessC2Entry.measurable_escaping_canonicalClosedTaylorCertificateIndex
