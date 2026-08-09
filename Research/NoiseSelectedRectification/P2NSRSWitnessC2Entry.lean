import Research.NoiseSelectedRectification.P2NSRSPositiveWitnessOwnership
import Research.NoiseSelectedRectification.P2NSRSClosedGridTaylor

/-!
# Concrete C² entry for the NSR-S closed-grid selector

This is a deliberately small bridge: it instantiates the generic N0 selector
on the actual periodic mixed-codimension witness.  Keeping it separate from
the selector and from the witness geometry prevents a generic `C²` theorem
from being mistaken for evidence that a named witness has entered the live
route.

The escaping witness is intentionally not asserted here as a positive
instance.  Its role is the complementary sharpness statement: local regular
certificates do not by themselves yield the global nonescape budget required
later in N2--N3.
-/

namespace VPSP.P2NSRSWitnessC2Entry

open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSClosedGridTaylor
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- The periodic mixed fibre has a literal closed-grid Taylor certificate at
every ambient point, obtained from its proved `C²` forward map. -/
theorem periodic_hasClosedIntegerTaylorCertificates :
    HasClosedIntegerTaylorCertificates periodicNSRSSkeleton :=
  hasClosedIntegerTaylorCertificates_of_contDiff periodicNSRSSkeleton
    contDiff_periodicPlaneForward

/-- Each fixed periodic closed-grid certificate layer is Borel. -/
theorem periodic_closedIntegerTaylorCertificateLayers_measurable :
    ∀ n, MeasurableSet {x | IsClosedIntegerTaylorCertificate periodicNSRSSkeleton x n} :=
  hasBorelClosedIntegerTaylorCertificateLayers_of_contDiff periodicNSRSSkeleton
    contDiff_periodicPlaneForward

/-- The periodic witness's least Taylor certificate is a Borel natural-valued
map, so its radius and remainder are not hidden nonmeasurable choices. -/
theorem measurable_periodic_canonicalClosedTaylorCertificateIndex :
    Measurable (canonicalClosedTaylorCertificateIndex periodicNSRSSkeleton
      periodic_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorCertificateIndex_of_contDiff periodicNSRSSkeleton
    contDiff_periodicPlaneForward

theorem measurable_periodic_canonicalClosedTaylorWindow :
    Measurable (canonicalClosedTaylorWindow periodicNSRSSkeleton
      periodic_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorWindow_of_contDiff periodicNSRSSkeleton
    contDiff_periodicPlaneForward

theorem measurable_periodic_canonicalClosedTaylorRemainder :
    Measurable (canonicalClosedTaylorRemainder periodicNSRSSkeleton
      periodic_hasClosedIntegerTaylorCertificates) :=
  measurable_canonicalClosedTaylorRemainder_of_contDiff periodicNSRSSkeleton
    contDiff_periodicPlaneForward

end

end VPSP.P2NSRSWitnessC2Entry

#print axioms
  VPSP.P2NSRSWitnessC2Entry.measurable_periodic_canonicalClosedTaylorCertificateIndex
